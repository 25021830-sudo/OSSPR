#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Mo hinh SAT cho Open Shop Scheduling with Repetitions (OSSPR) bang PySAT.

Cai dat theo file "Mo_Hinh_SAT_OSSPR_final.pdf" (Abreu et al. 2021):
  Muc 2   pre-processing: pmin, ES = 0, LS = UB - pmin, LB (cong thuc (19))
  Muc 4.1 lien ket s, x + khoa bien          Muc 4.4 khong chong lan tren may
  Muc 4.2 ALO/AMO gan may                    Muc 4.5 khong chong lan trong job
  Muc 4.3 moi job tham moi may >= 1 lan      Muc 4.6 gioi han Cmax <= UB
Toi uu hoa: giai lap bai toan quyet dinh "co lich nao Cmax <= UB khong?"
(tim kiem nhi phan tren [LB, UB0] hoac giam dan UB).

Vi du:
  python osspr_sat.py --demo
  python osspr_sat.py --csv Brucker_instances.csv --instance j3-per0-1 --seed 1
  python osspr_sat.py --taillard 4 4 1166510396 164000672 --scale 10
"""
import argparse
import csv
import json
import random
import re
import sys
import threading
import time

from pysat.formula import IDPool
from pysat.solvers import Solver


# --------------------------------------------------------------------------
# 1. Instance
# --------------------------------------------------------------------------
class Instance:
    """P[i][j] = thoi gian job j tren may i (du lieu co dien, 1 so cho moi cap).
    reps[j]   = so nguyen cong lap them cua job j.
    Job j co m + reps[j] nguyen cong; che do "sao chep": moi nguyen cong cua
    job j co p_{o,k} = P[k][j] (quy uoc p^k_ij = p_ij cua Theorem 3.1)."""

    def __init__(self, name, n, m, P, reps):
        self.name, self.n, self.m, self.reps = name, n, m, list(reps)
        self.ops, self.job_ops, self.p = [], [[] for _ in range(n)], []
        for j in range(n):
            for idx in range(m + reps[j]):
                o = len(self.ops)
                self.ops.append((j, idx))
                self.job_ops[j].append(o)
                self.p.append([P[k][j] for k in range(m)])
        self.N = len(self.ops)

    def job(self, o):
        return self.ops[o][0]


def load_csv_instance(path, name):
    with open(path, newline="", encoding="utf-8") as f:
        for row in csv.DictReader(f, delimiter=";"):
            if row["ID"] == name:
                n, m = int(row["n"]), int(row["m"])
                P = [[int(v) for v in b.split(",")]
                     for b in re.findall(r"\[([^\]]*)\]", row["p"])]
                assert len(P) == m and all(len(r) == n for r in P)
                return n, m, P
    raise SystemExit(f"Khong tim thay instance '{name}' trong {path}")


def make_reps(n, rng):
    """0..2 lan lap cho moi job, dam bao it nhat 1 job duoc lap >= 1 lan."""
    reps = [rng.randint(0, 2) for _ in range(n)]
    if sum(reps) == 0:
        reps[rng.randrange(n)] = 1
    return reps


# --------------------------------------------------------------------------
# 2. Can duoi LB (cong thuc (19)) va heuristic UB ban dau
# --------------------------------------------------------------------------
def lower_bound(inst):
    m = inst.m
    term_job = 0
    for j in range(inst.n):
        os_ = inst.job_ops[j]
        s = sum(min(inst.p[o][k] for o in os_) for k in range(m))
        extra = (len(os_) - m) * min(inst.p[o][k] for o in os_ for k in range(m))
        term_job = max(term_job, s + extra)
    term_mach = max(sum(min(inst.p[o][k] for o in inst.job_ops[j])
                        for j in range(inst.n)) for k in range(m))
    return max(term_job, term_mach)


def greedy_schedule(inst):
    """Heuristic list scheduling cho UB0. m nguyen cong dau cua moi job bi ep
    vao may 0..m-1 (de thoa phu may), cac nguyen cong lap chon may som nhat."""
    m = inst.m
    job_free = [0] * inst.n
    mach_free = [0] * m
    todo = set(range(inst.N))
    sched = []
    while todo:
        best = None
        for o in todo:
            j, idx = inst.ops[o]
            ks = [idx] if idx < m else range(m)
            for k in ks:
                st = max(job_free[j], mach_free[k])
                key = (st, -inst.p[o][k], o, k)
                if best is None or key < best:
                    best = key
        st, _, o, k = best
        en = st + inst.p[o][k]
        j = inst.job(o)
        job_free[j] = mach_free[k] = en
        sched.append((o, k, st, en))
        todo.remove(o)
    return sched


# --------------------------------------------------------------------------
# 3. Bo ma hoa SAT
# --------------------------------------------------------------------------
def neg(l):
    return (not l) if isinstance(l, bool) else -l


class Encoder:
    def __init__(self, inst, UB, augment=False, sym=True, full44=False):
        self.inst, self.UB = inst, UB
        self.augment, self.sym, self.full44 = augment, sym, full44
        self.pool = IDPool()
        self.clauses = []
        self.unsat = False
        self.pmin = [min(r) for r in inst.p]
        self.LS = [UB - pm for pm in self.pmin]          # ES(o) = 0
        if min(self.LS) < 0:
            self.unsat = True
            return
        self.build()

    # --- bien --------------------------------------------------------------
    def X(self, o, t):
        """Quy uoc ngoai mien (Muc 2): x=TRUE khi t<=ES=0, FALSE khi t>=LS+1."""
        if t <= 0:
            return True
        if t >= self.LS[o] + 1:
            return False
        return self.pool.id(("x", o, t))

    def S(self, o, t):
        return self.pool.id(("s", o, t))

    def M(self, o, k):
        return self.pool.id(("m", o, k))

    def Y(self, o1, o2):
        return self.pool.id(("y", o1, o2))

    def add(self, lits):
        out = []
        for l in lits:
            if isinstance(l, bool):
                if l:
                    return           # literal TRUE -> menh de thoa san
                continue             # literal FALSE -> xoa khoi menh de
            out.append(l)
        if not out:
            self.unsat = True
        self.clauses.append(out)

    # --- cac nhom rang buoc -----------------------------------------------
    def build(self):
        inst, UB, LS = self.inst, self.UB, self.LS
        m, N = inst.m, inst.N
        p = inst.p

        # 4.1 lien ket s, x, tinh don dieu; khoa bien nam trong quy uoc X()
        for o in range(N):
            for t in range(0, LS[o] + 1):
                s, xt, xt1 = self.S(o, t), self.X(o, t), self.X(o, t + 1)
                self.add([-s, xt])
                self.add([-s, neg(xt1)])
                self.add([neg(xt), xt1, s])
                self.add([neg(xt1), xt])          # x_{t+1} -> x_t

        # 4.2 gan may duy nhat (ALO + AMO)
        for o in range(N):
            self.add([self.M(o, k) for k in range(m)])
            for k1 in range(m):
                for k2 in range(k1 + 1, m):
                    self.add([-self.M(o, k1), -self.M(o, k2)])

        # 4.3 moi job tham moi may it nhat mot lan
        for j in range(inst.n):
            for k in range(m):
                self.add([self.M(o, k) for o in inst.job_ops[j]])

        # 4.4 / 4.5 khong chong lan
        for o1 in range(N):
            for o2 in range(o1 + 1, N):
                same_job = inst.job(o1) == inst.job(o2)
                if same_job:
                    self.job_disjunctive(o1, o2)
                if (not same_job) or self.full44:
                    self.machine_disjunctive(o1, o2)
                if self.sym and same_job and p[o1] == p[o2]:
                    # nguyen cong giong het nhau trong cung job: hoan doi duoc
                    self.add([self.Y(o1, o2)])

        # 4.6 gioi han Cmax <= UB
        for o in range(N):
            for k in range(m):
                self.add([-self.M(o, k), neg(self.X(o, UB - p[o][k] + 1))])

    def trange(self, o, k):
        """t hop le cua o tren may k: o phai xong truoc UB (cat bo menh de du)."""
        return range(0, min(self.LS[o], self.UB - self.inst.p[o][k]) + 1)

    def machine_disjunctive(self, o1, o2):
        p, m = self.inst.p, self.inst.m
        y = self.Y(o1, o2)
        for k in range(m):
            if self.augment:
                sm = self.pool.id(("sm", o1, o2, k))
                self.add([-self.M(o1, k), -self.M(o2, k), sm])
                self.add([-sm, self.M(o1, k)])
                self.add([-sm, self.M(o2, k)])
                guard = [-sm]
            else:
                guard = [-self.M(o1, k), -self.M(o2, k)]
            for t in self.trange(o1, k):               # chieu o1 truoc o2
                self.add(guard + [-y, -self.S(o1, t), self.X(o2, t + p[o1][k])])
            for t in self.trange(o2, k):               # chieu o2 truoc o1
                self.add(guard + [y, -self.S(o2, t), self.X(o1, t + p[o2][k])])
            if self.augment:                           # menh de tang cuong (khong y)
                for t in self.trange(o1, k):
                    self.add([-sm, -self.S(o1, t), self.X(o2, t + p[o1][k]),
                              neg(self.X(o2, t - p[o2][k] + 1))])

    def job_disjunctive(self, o1, o2):
        p, m = self.inst.p, self.inst.m
        y = self.Y(o1, o2)
        for k1 in range(m):
            for t in self.trange(o1, k1):              # o1 truoc o2
                self.add([-self.M(o1, k1), -y, -self.S(o1, t),
                          self.X(o2, t + p[o1][k1])])
        for k2 in range(m):
            for t in self.trange(o2, k2):              # o2 truoc o1
                self.add([-self.M(o2, k2), y, -self.S(o2, t),
                          self.X(o1, t + p[o2][k2])])
        if self.augment:
            for k1 in range(m):
                for k2 in range(m):
                    for t in self.trange(o1, k1):
                        self.add([-self.M(o1, k1), -self.M(o2, k2), -self.S(o1, t),
                                  self.X(o2, t + p[o1][k1]),
                                  neg(self.X(o2, t - p[o2][k2] + 1))])

    # --- giai va giai ma ----------------------------------------------------
    def solve(self, solver_name="g4", timeout=None):
        """Tra ve (status, schedule). status: True=SAT, False=UNSAT, None=timeout."""
        if self.unsat:
            return False, None
        solver = Solver(name=solver_name, bootstrap_with=self.clauses)
        timer = None
        try:
            if timeout:
                timer = threading.Timer(timeout, solver.interrupt)
                timer.start()
                status = solver.solve_limited(expect_interrupt=True)
            else:
                status = solver.solve()
            if status:
                return True, self.decode(set(l for l in solver.get_model() if l > 0))
            return status, None
        finally:
            if timer:
                timer.cancel()
            solver.delete()

    def decode(self, pos):
        inst, sched = self.inst, []
        for o in range(inst.N):
            ks = [k for k in range(inst.m) if self.M(o, k) in pos]
            assert len(ks) == 1, f"nguyen cong {o} duoc gan {len(ks)} may"
            k = ks[0]
            start = 0
            for t in range(1, self.LS[o] + 1):
                if self.X(o, t) in pos:
                    start = t
            sched.append((o, k, start, start + inst.p[o][k]))
        return sched


# --------------------------------------------------------------------------
# 4. Kiem tra nghiem doc lap
# --------------------------------------------------------------------------
def check_schedule(inst, sched, bound=None):
    assert len(sched) == inst.N
    by_mach = [[] for _ in range(inst.m)]
    by_job = [[] for _ in range(inst.n)]
    for o, k, st, en in sched:
        assert st >= 0 and en - st == inst.p[o][k], "thoi gian xu ly sai"
        by_mach[k].append((st, en, o))
        by_job[inst.job(o)].append((st, en, o, k))
    for k in range(inst.m):                                   # may don nang luc
        L = sorted(by_mach[k])
        for a, b in zip(L, L[1:]):
            assert a[1] <= b[0], f"chong lan tren may {k}: {a} / {b}"
    for j in range(inst.n):                                   # job khong chay dong thoi
        L = sorted(by_job[j])
        for a, b in zip(L, L[1:]):
            assert a[1] <= b[0], f"chong lan trong job {j}: {a} / {b}"
        assert {x[3] for x in L} == set(range(inst.m)), f"job {j} chua tham du may"
    cmax = max(en for _, _, _, en in sched)
    if bound is not None:
        assert cmax <= bound, f"Cmax {cmax} > {bound}"
    return cmax


# --------------------------------------------------------------------------
# 5. Vong lap toi uu
# --------------------------------------------------------------------------
def optimize(inst, strategy="binary", solver="g4", timeout=None,
             augment=False, sym=True, full44=False, verbose=True):
    log = (lambda *a: print(*a, flush=True)) if verbose else (lambda *a: None)
    LB = lower_bound(inst)
    best = greedy_schedule(inst)
    hi = check_schedule(inst, best)
    lo = LB
    log(f"[init] ops={inst.N}  LB={LB}  UB0={hi} (heuristic)")
    proven = False
    calls = 0
    while lo < hi:
        ub = (lo + hi) // 2 if strategy == "binary" else hi - 1
        t0 = time.time()
        enc = Encoder(inst, ub, augment=augment, sym=sym, full44=full44)
        t1 = time.time()
        status, sched = enc.solve(solver, timeout)
        calls += 1
        log(f"[solve] UB={ub}: {'SAT' if status else 'UNSAT' if status is False else 'TIMEOUT'}"
            f"  vars={enc.pool.top} clauses={len(enc.clauses)}"
            f"  build={t1 - t0:.2f}s solve={time.time() - t1:.2f}s")
        if status is None:
            break
        if status:
            cmax = check_schedule(inst, sched, bound=ub)
            best, hi = sched, cmax
        else:
            lo = ub + 1
    else:
        proven = True
    return dict(LB=LB, best=hi, schedule=best, optimal=proven, solver_calls=calls)


# --------------------------------------------------------------------------
# 6. CLI
# --------------------------------------------------------------------------
def print_schedule(inst, sched):
    for k in range(inst.m):
        row = sorted((st, en, o) for o, kk, st, en in sched if kk == k)
        txt = "  ".join(f"J{inst.job(o) + 1}.o{inst.ops[o][1] + 1}[{st},{en})"
                        for st, en, o in row)
        print(f"  May {k + 1}: {txt}")


def main():
    ap = argparse.ArgumentParser(description="OSSPR -> SAT (PySAT)")
    ap.add_argument("--demo", action="store_true", help="instance nho co san")
    ap.add_argument("--csv", help="file Brucker_instances.csv")
    ap.add_argument("--instance", help="ID instance, vd j3-per0-1")
    ap.add_argument("--taillard", nargs=4, type=int, metavar=("N", "M", "TSEED", "MSEED"),
                    help="sinh instance open shop cua Taillard (Bang 6), vd 4 4 1166510396 164000672")
    ap.add_argument("--seed", type=int, default=1, help="seed sinh so lan lap")
    ap.add_argument("--scale", type=int, default=1,
                    help="chia thoi gian cho SCALE (lam tron len) de thu nghiem; "
                         "ket qua la cua instance DA SCALE, khong phai instance goc")
    ap.add_argument("--strategy", choices=["binary", "linear"], default="binary")
    ap.add_argument("--solver", default="g4", help="g4 (glucose4), cd (cadical153), m22...")
    ap.add_argument("--timeout", type=float, default=None, help="giay moi lan giai")
    ap.add_argument("--augment", action="store_true", help="them menh de tang cuong + sm")
    ap.add_argument("--no-sym", action="store_true", help="tat pha doi xung")
    ap.add_argument("--full44", action="store_true",
                    help="sinh ca Muc 4.4 cho cap cung job (du thua voi 4.5)")
    ap.add_argument("--json", help="ghi nghiem ra file JSON")
    a = ap.parse_args()

    rng = random.Random(a.seed)
    if a.demo:
        n, m, P, name = 2, 2, [[4, 3], [6, 2]], "demo"
        reps = [1, 0]
    elif a.taillard:
        from tools.taillard_openshop import openshop, to_machine_matrix
        n, m, ts, ms = a.taillard
        P = to_machine_matrix(*openshop(n, m, ts, ms))
        name = f"taillard_{n}x{m}_{ts}"
        reps = make_reps(n, rng)
    elif a.csv and a.instance:
        n, m, P = load_csv_instance(a.csv, a.instance)
        name = a.instance
        zeros = sum(v == 0 for r in P for v in r)
        if zeros:
            print(f"[data] {zeros} gia tri p = 0 duoc doi thanh 1 (mo hinh yeu cau p > 0)")
        P = [[max(1, v) for v in r] for r in P]
        reps = make_reps(n, rng)
    else:
        ap.error("can --demo, --taillard, hoac --csv + --instance")
    if a.scale > 1:
        P = [[-(-v // a.scale) for v in r] for r in P]
        print(f"[data] da scale thoi gian /{a.scale} (lam tron len)")
    inst = Instance(name, n, m, P, reps)
    print(f"[instance] {name}: n={n} m={m} so_lap={reps} tong_nguyen_cong={inst.N}")

    res = optimize(inst, a.strategy, a.solver, a.timeout,
                   augment=a.augment, sym=not a.no_sym, full44=a.full44)
    tag = "TOI UU" if res["optimal"] else "tot nhat tim duoc (chua chung minh)"
    print(f"\nCmax = {res['best']}  ({tag}),  LB = {res['LB']},  "
          f"so lan goi solver = {res['solver_calls']}")
    print_schedule(inst, res["schedule"])
    if a.json:
        with open(a.json, "w", encoding="utf-8") as f:
            json.dump({"instance": name, "n": n, "m": m, "reps": reps,
                       "Cmax": res["best"], "LB": res["LB"], "optimal": res["optimal"],
                       "schedule": [dict(op=o, job=inst.job(o), machine=k, start=s, end=e)
                                    for o, k, s, e in res["schedule"]]}, f, indent=2)


if __name__ == "__main__":
    main()
