"""States (boundary value c, cells 1..k) of the right half-plane under an alternating column that can
stay outside the main trap T35 forever, for some choice of cell k+1 at each step.
Greatest fixed point: alive = not in T35; alive &= alive[next with f=0] | alive[next with f=1].
Then the structure of the surviving graph: sizes, branching, strongly connected components."""
import sys, numpy as np
k = int(sys.argv[1])
T = set()
for line in open('../agents-2026-11-22/survivors/cert_T35.txt'):
    if line.startswith('#'): continue
    p, s = line.split(); T.add((int(p), int(s)))
N = 1 << k; M = N - 1
s = np.arange(N, dtype=np.int64)
def nxt(c, f):
    full = s | (f << k)
    return (1 - c) * N + ((((full << 1) | c) ^ (full | (full >> 1))) & M)
NX = [np.concatenate([nxt(0, f), nxt(1, f)]) for f in (0, 1)]
alive = np.ones(2 * N, dtype=bool)
low = s & 0xFFFF
for c in (0, 1):
    tc = np.zeros(1 << 16, dtype=bool)
    for (p, v) in T:
        if p == c: tc[v] = True
    alive[c * N:(c + 1) * N] = ~tc[low]
it = 0
while True:
    new = alive & (alive[NX[0]] | alive[NX[1]])
    it += 1
    if new.sum() == alive.sum(): break
    alive = new
idx = np.nonzero(alive)[0]
print(f"k={k}: {len(idx)} of {2*N} states can avoid T35 forever ({it} rounds)")
a0 = alive[NX[0][idx]]; a1 = alive[NX[1][idx]]
print("  states with both continuations alive:", int((a0 & a1).sum()))
np.save(f"alive_k{k}.npy", idx)
# SCCs of the surviving graph
import scipy.sparse as sp
from scipy.sparse.csgraph import connected_components
pos = -np.ones(2 * N, dtype=np.int64); pos[idx] = np.arange(len(idx))
rows = []; cols = []
for f, a in ((0, a0), (1, a1)):
    rows.append(np.arange(len(idx))[a]); cols.append(pos[NX[f][idx][a]])
rows = np.concatenate(rows); cols = np.concatenate(cols)
A = sp.csr_matrix((np.ones(len(rows)), (rows, cols)), shape=(len(idx), len(idx)))
A.data[:] = 1
n, lab = connected_components(A, directed=True, connection='strong')
sz = np.bincount(lab)
# edges inside each SCC
same = lab[rows] == lab[cols]
ein = np.bincount(lab[rows][same], minlength=n)
nontriv = [(int(sz[i]), int(ein[i])) for i in range(n) if ein[i] > 0]
nontriv.sort(reverse=True)
print("  recurrent components (states, internal edges):", nontriv[:30], "count", len(nontriv))
print("  components with more edges than states (branching inside):", sum(1 for a, b in nontriv if b > a))
np.save(f"lab_k{k}.npy", lab)
