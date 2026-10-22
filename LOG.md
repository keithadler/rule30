# Work log (append only)

## 2026-10-22
- Surveyed what is proven (Jen 1986: two columns cannot both be periodic; single column open). No accepted proof of any of the three problems found.
- Brute force, `src/seeds.c`: every finite seed of width 2..20 and all 2^23 seeds of width 24, 2400 steps, tail 900..2400, periods up to 600,
  every column inside the seed. Result: zero eventually periodic columns. Detector validated on Rule 90 (finds hits).
- Observation: a periodicity contradiction cannot come from the rule alone (the all-zero configuration has a periodic center column).
  A boundary condition (finite seed / single cell) is required.
- SAT, `src/sat_period.py`: for seed half-width A, asks whether any seed makes column 0 satisfy c(t)=c(t+p) on [t0,T].
  Validated on Rule 90 (SAT, models re-simulated and verified). Rule 30, A=8, T=150, t0=20, p=1..12: UNSAT in about 2 s each.
- Scaling run `src/mint.py` (shortest T giving UNSAT, per A and p) started; result to be recorded here.

Status: no solution to any prize problem. Evidence only.
