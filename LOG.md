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

## 2026-10-22 (later)
- Unpruned scaling, t0=0, shortest UNSAT horizon T (p: T) at A=4: 1:6 2:7 3:10 4:11 6:14 8:18 12:18; A=8: 1:10 2:15 3:17 4:17 6:18 8:18 12:25;
  A=16: 1:18 2:26 3:24 4:26 6:30 8:32 12:33. Stopped before A=32.
- Banded encoding, implemented as exact backward-cone pruning (`prune=True` in `src/sat_period.py`): keep cell (t,i) only if |i| <= T-t,
  since nothing else can reach column 0 by time T. Not a relaxation. `src/compare_prune.py` checks it against the full encoding on
  144 Rule 30/Rule 90 instances: 0 mismatches, every SAT model re-simulated. Halves the clause count (A=32, T=120: 154675 -> 73887).
- A free-edge band (cells outside |i|<=w unconstrained) is NOT used: Rule 30 is left-permutive, so it is always satisfiable and says nothing.
- Period 2, pruned, t0=0 (`results/period2_minT.txt`): first UNSAT horizon T = 7, 15, 26, 41, 76 for A = 4, 8, 16, 32, 64
  (T-A = 3, 7, 10, 9, 12). A=64 took 143 s, the hard part is the instance just at the threshold. A=128 running.
