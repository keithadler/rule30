"""Pruned (backward-cone) encoding must agree with the full encoding on SAT/UNSAT, and be smaller."""
import time, itertools
from pysat.solvers import Cadical153
from sat_period import build, sim
bad = 0
for rule in (30, 90):
    for A, T, p, t0 in itertools.product([2, 4, 6], [12, 20, 30], [1, 2, 3, 5], [0, 4]):
        if t0 + p > T: continue
        res = []
        for prune in (False, True):
            cl, X = build(A, T, p, t0, rule=rule, prune=prune)
            s = Cadical153(bootstrap_with=cl); r = s.solve()
            if r:
                m = set(v for v in s.get_model() if v > 0)
                seed = sum(1 << (i + A) for i in range(-A, A + 1) if (0, i) in X and X[0, i] in m)
                cols = sim(seed, A, T, rule)
                assert all(cols[t] == cols[t + p] for t in range(t0, T - p + 1)), ("bad model", rule, A, T, p, t0, prune)
            res.append((r, len(cl)))
        if res[0][0] != res[1][0]:
            bad += 1; print("MISMATCH", rule, A, T, p, t0, res)
print("mismatches:", bad)
cl0, _ = build(32, 120, 4, 0); cl1, _ = build(32, 120, 4, 0, prune=True)
print("clauses A=32 T=120: full", len(cl0), "pruned", len(cl1))
