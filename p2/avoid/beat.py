"""For each recurrent component of the T35-avoiding graph at window k: is column 1 forced to be periodic?
Finds the period m of the component (gcd of cycle lengths) and tests whether cell 1 is a function of the phase mod m."""
import sys, math, numpy as np
from collections import defaultdict
k = int(sys.argv[1]); N = 1 << k; M = N - 1
idx = np.load(f"alive_k{k}.npy"); lab = np.load(f"lab_k{k}.npy")
alive = set(idx.tolist())
def nx(v, f):
    c, s = divmod(v, N); full = s | (f << k)
    return (1 - c) * N + ((((full << 1) | c) ^ (full | (full >> 1))) & M)
comp = defaultdict(list)
for v, l in zip(idx.tolist(), lab.tolist()): comp[l].append(v)
L = dict(zip(idx.tolist(), lab.tolist()))
for l, vs in sorted(comp.items(), key=lambda x: -len(x[1])):
    S = set(vs)
    if not any(nx(v, f) in S for v in vs for f in (0, 1)): continue
    phi = {vs[0]: 0}; q = [vs[0]]; m = 0
    while q:
        a = q.pop()
        for f in (0, 1):
            b = nx(a, f)
            if b not in S: continue
            if b not in phi: phi[b] = phi[a] + 1; q.append(b)
            else: m = math.gcd(m, phi[a] + 1 - phi[b])
    cls = defaultdict(set)
    for v in vs: cls[phi[v] % m].add(v & 1)
    forced = all(len(x) == 1 for x in cls.values())
    word = ''.join(str(min(cls[r])) if len(cls[r]) == 1 else '*' for r in range(m))
    # can the component be left to another alive state (i.e. is it a dead end or a way station)?
    exits = sum(1 for v in vs for f in (0, 1) if nx(v, f) in alive and nx(v, f) not in S)
    print(f"k={k} component of {len(vs)} states: period {m}, column 1 forced periodic: {forced}, column 1 over a period: {word}, exits to other alive states: {exits}")
