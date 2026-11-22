# Reproducing the results

```bash
python3 -m venv .venv && .venv/bin/pip install python-sat
cc -O3 -march=native -o seeds src/seeds.c
./seeds 14 0 8192                     # finite-seed periodic-column scan; prints one line per hit, none expected
PYTHONPATH=src .venv/bin/python src/sat_period.py 8 150 20 12 30   # SAT: A=8, T=150, t0=20, periods 1..12, Rule 30
PYTHONPATH=src .venv/bin/python src/sat_period.py 5 120 10 6 90    # sanity: Rule 90 must be SAT and verified
```

Lean (core only): `lean lean/ConstColumn.lean` with Lean 4.35.0; it prints `'no_const_column' depends on axioms: [propext, Classical.choice, Quot.sound]` and nothing else.

Period 2 (2026-11-21; scripts in `p2/`, described in `LOG.md` and in the public repo's `PERIOD2_NOTES.md`):

```bash
cd lean && lake build ConstColumn Reduction Period2 Repeat      # Lean 4.35.0, core only; prints the axioms of each main theorem
cd p2 && python3 megacheck.py 0 100000                          # forced left half for the empty right half, to depth 100,000
cd p2 && python3 megabatch.py 10 2000 3                         # every right half of width <= 10, depth 2,000, 3 processes
cd p2 && python3 layer.py 20000 && python3 merge.py 6000 60     # the strip beside the center; the merging test
cd p2 && python3 repeat_check.py 7 && python3 repeat.py 10 300  # the repetition lemma on all small seeds; its strength
cd p2 && ../.venv/bin/python rowlang_sat.py 48 14               # exact count of possible rows at look-back 48 (python-sat)
cd p2 && ../.venv/bin/python rightlang_sat.py 30 0              # right-side language to length 30 (length 48 takes hours)
```
