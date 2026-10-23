# Reproducing the results

```bash
python3 -m venv .venv && .venv/bin/pip install python-sat
cc -O3 -march=native -o seeds src/seeds.c
./seeds 14 0 8192                     # finite-seed periodic-column scan; prints one line per hit, none expected
PYTHONPATH=src .venv/bin/python src/sat_period.py 8 150 20 12 30   # SAT: A=8, T=150, t0=20, periods 1..12, Rule 30
PYTHONPATH=src .venv/bin/python src/sat_period.py 5 120 10 6 90    # sanity: Rule 90 must be SAT and verified
```

Lean (core only): `lean lean/ConstColumn.lean` with Lean 4.35.0; it prints `'no_const_column' depends on axioms: [propext, Classical.choice, Quot.sound]` and nothing else.
