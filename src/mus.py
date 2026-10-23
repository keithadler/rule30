"""Minimal unsatisfiable subsets of the Rule 30 periodic-column instance (pruned encoding).
Groups (each guarded by a selector): one per cell update (t+1,i), one per periodicity equation t, and the nonzero-seed clause.
Aux definitions are hard (they are definitional and always satisfiable). A MUS says which constraints the contradiction really needs.
Usage: mus.py p T A1 A2 ..."""
import sys, time
from pysat.solvers import Glucose4

def build_groups(A, T, p, t0=0, col=0):
    nv = [0]
    def new():
        nv[0] += 1; return nv[0]
    X = {}
    for t in range(T + 1):
        lim = min(A + t, T - t)
        for i in range(-lim, lim + 1):
            X[t, i] = new()
    get = lambda t, i: X.get((t, i)) if (t, i) in X else (None if abs(i) > A + t else (_ for _ in ()).throw(AssertionError))
    hard, groups = [], {}
    for t in range(T):
        for i in range(-(A + t + 1), A + t + 2):
            y = X.get((t + 1, i))
            if y is None: continue
            l, c, r = get(t, i - 1), get(t, i), get(t, i + 1)
            if c is None and r is None: o = None
            elif c is None: o = r
            elif r is None: o = c
            else:
                o = new(); hard.extend([[-c, o], [-r, o], [c, r, -o]])
            if l is None and o is None: g = [[-y]]
            elif l is None: g = [[-y, o], [y, -o]]
            elif o is None: g = [[-y, l], [y, -l]]
            else: g = [[-y, l, o], [-y, -l, -o], [y, -l, o], [y, l, -o]]
            groups[("cell", t + 1, i)] = g
    for t in range(t0, T - p + 1):
        a, b = X[t, col], X[t + p, col]
        groups[("per", t, 0)] = [[-a, b], [a, -b]]
    groups[("nonzero", 0, 0)] = [[X[0, i] for i in range(-A, A + 1) if (0, i) in X]]
    return hard, groups, nv[0]

def mus(A, T, p):
    hard, groups, n = build_groups(A, T, p)
    sel = {}
    s = Glucose4()
    for c in hard: s.add_clause(c)
    for k, g in groups.items():
        n += 1; sel[k] = n
        for c in g: s.add_clause(c + [-n])
    keys = list(groups)
    if s.solve(assumptions=[sel[k] for k in keys]): return None
    core = [k for k in keys if sel[k] in set(s.get_core())]
    # deletion-based minimization
    cur = list(core)
    for k in list(core):
        if k not in cur: continue
        trial = [x for x in cur if x != k]
        if s.solve(assumptions=[sel[x] for x in trial]):
            continue  # k is needed
        c2 = set(s.get_core()); cur = [x for x in trial if sel[x] in c2]
    return cur

if __name__ == "__main__":
    p, T = int(sys.argv[1]), int(sys.argv[2])
    for A in map(int, sys.argv[3:]):
        t = time.time(); m = mus(A, T, p)
        if m is None: print(f"A={A} T={T} p={p}: SAT"); continue
        cells = sorted(k for k in m if k[0] == "cell"); per = sorted(k for k in m if k[0] == "per")
        print(f"A={A} T={T} p={p}: MUS size {len(m)} = {len(cells)} cell updates + {len(per)} periodicity eqs"
              f" + {sum(k[0]=='nonzero' for k in m)} nonzero  ({time.time()-t:.0f}s)")
        print("  per t:", [k[1] for k in per])
        print("  cells (t,i):", [(k[1], k[2]) for k in cells], flush=True)
