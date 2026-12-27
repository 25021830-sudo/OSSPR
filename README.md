# OSSPR: mo hinh SAT cho Open Shop Scheduling with Repetitions

Cai dat bang PySAT cua mo hinh SAT cho bai toan open shop co lap nguyen cong
(OSSPR, Abreu et al. 2021, *Engineering Optimization*), cuc tieu makespan.
Ly thuyet (bien s, x, m, y va cac menh de) nam trong [`docs/`](docs/Mo_Hinh_SAT_OSSPR_final.pdf).

## Cai dat

```
python -m pip install -r requirements.txt
```

Luu y: goi dung la **`python-sat`** (khong phai `pysat`). Nen dung Python 3.11 hoac 3.12.

## Chay

```
python osspr_sat.py --demo
python osspr_sat.py --taillard 4 4 1166510396 164000672 --scale 10
python osspr_sat.py --csv data/Brucker_instances.csv --instance j3-per0-1 --seed 1
```

Tuy chon: `--strategy binary|linear`, `--solver g4|cd|m22`, `--timeout giay`, `--augment`,
`--no-sym`, `--full44`, `--scale K`, `--json file`.

## Cau truc

```
osspr_sat.py              bo giai SAT (ma hoa + vong lap toi uu + bo kiem tra nghiem)
tools/taillard_openshop.py   sinh instance open shop cua Taillard, tu kiem tra voi Bang 7
tools/cross_check.py      doi chieu gia tri toi uu voi CP-SAT (OR-Tools)
data/                     dat file du lieu o day (xem data/README.md)
docs/                     file PDF mo hinh SAT
```

## Quy uoc du lieu (can doc)

- Du lieu co dien chi co mot thoi gian cho moi cap (job, may). Phan lap duoc sinh them
  ngau nhien 0 den 2 nguyen cong cho moi job (theo `--seed`), thoi gian **sao chep** tu job do.
  Vi vay instance **khong trung** voi instance cua tac gia bai bao.
- Gia tri p = 0 trong du lieu Brucker duoc doi thanh 1 (mo hinh can p > 0).
- Ma hoa theo thoi diem nen kich thuoc tang theo UB; cac instance lon can `--scale`
  (ket qua khi do la cua instance da scale).
- Pha doi xung chi dung voi cach sao chep; tat bang `--no-sym` neu dung thoi gian rieng cho tung nguyen cong.

## Kiem chung

`tools/cross_check.py` so gia tri toi uu cua SAT voi CP-SAT tren nhieu instance va 5 bien the
cua ma hoa. Chay: `python tools/cross_check.py 0 3` (can `data/Brucker_instances.csv`, hoac dat bien
moi truong `BRUCKER_CSV`).

## Tai lieu tham khao

- Abreu, Araujo, Prata, Nagano, Moccellin (2021). *A new variable neighbourhood search with a constraint
  programming search strategy for the open shop scheduling problem with operation repetitions.*
  Engineering Optimization. doi:10.1080/0305215X.2021.1957101
- Taillard (1993). *Benchmarks for basic scheduling problems.* EJOR 64(2), 278-285.
- Brucker, Hurink, Jurisch, Wostmann (1997). *A branch & bound algorithm for the open-shop problem.* DAM 76.
- Gueret, Prins (1998, 1999).
