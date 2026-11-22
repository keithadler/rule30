"""Inside the big T35-avoiding component at window k: the automaton of e (cell 1 at boundary-0 times), written as gaps.
Prints the minimised picture: for each determinised state reached right after an e=1 event, the possible next gaps."""
import sys, numpy as np
from collections import defaultdict, Counter
k = int(sys.argv[1]); N = 1 << k; M = N - 1
idx = np.load(f"alive_k{k}.npy"); lab = np.load(f"lab_k{k}.npy")
big = Counter(lab.tolist()).most_common(1)[0][0]
S = set(v for v, l in zip(idx.tolist(), lab.tolist()) if l == big)
def nx(v, f):
    c, s = divmod(v, N); full = s | (f << k)
    return (1 - c) * N + ((((full << 1) | c) ^ (full | (full >> 1))) & M)
succ = {v: [w for w in {nx(v, 0), nx(v, 1)} if w in S] for v in S}
def two(sub):  # two time steps
    return frozenset(x for v in sub for w in succ[v] for x in succ[w])
ev = frozenset(v for v in S if v < N and v & 1)
print("event states (boundary 0, cell 1 = 1):", len(ev), " cells 1..6 patterns at events:", sorted(Counter(format(v & 63, '06b')[::-1] for v in ev).items()))
ids = {}; trans = {}; todo = [ev]; ids[ev] = 0
while todo:
    sub = todo.pop(); out = {}
    cur = two(sub); d = 1
    while cur and d < 60:
        hit = frozenset(v for v in cur if v & 1)
        if hit:
            if hit not in ids: ids[hit] = len(ids); todo.append(hit)
            out[d] = ids[hit]
        cur = two(frozenset(v for v in cur if not v & 1)); d += 1
    if cur: out['inf'] = 'zeros can continue'
    trans[ids[sub]] = out
print("determinised event states:", len(ids))
allg = Counter(g for o in trans.values() for g in o)
print("gaps that occur:", sorted(allg.items(), key=lambda x: str(x[0])))
if len(ids) <= 60:
    for i in sorted(trans): print(i, trans[i])
