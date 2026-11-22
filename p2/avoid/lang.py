"""Column-1 words readable inside the big T35-avoiding component at window k: how many of each length?"""
import sys, numpy as np
from collections import defaultdict, Counter
k = int(sys.argv[1]); nmax = int(sys.argv[2]); N = 1 << k; M = N - 1
idx = np.load(f"alive_k{k}.npy"); lab = np.load(f"lab_k{k}.npy")
big = Counter(lab.tolist()).most_common(1)[0][0]
S = set(v for v, l in zip(idx.tolist(), lab.tolist()) if l == big)
def nx(v, f):
    c, s = divmod(v, N); full = s | (f << k)
    return (1 - c) * N + ((((full << 1) | c) ^ (full | (full >> 1))) & M)
succ = {v: [w for w in {nx(v, 0), nx(v, 1)} if w in S] for v in S}
# start at boundary value 0 states; read cell 1 every step
cur = {frozenset(v for v in S if v < N): 1}
counts = []
for n in range(nmax):
    new = defaultdict(int)
    for sub, cnt in cur.items():
        for b in (0, 1):
            t = frozenset(w for v in sub if (v & 1) == b for w in succ[v])
            if t: new[t] += cnt
    cur = new; counts.append(sum(cur.values()))
    if len(cur) > 200000: print("too many subsets"); break
print(f"k={k} words of column 1 of length 1..{len(counts)}:", counts)
print("distinct subsets at the end:", len(cur))
