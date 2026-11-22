import sys, numpy as np
from collections import Counter
k = int(sys.argv[1]); N = 1 << k; M = N - 1
idx = np.load(f"alive_k{k}.npy")
pos = -np.ones(2 * N, dtype=np.int64); pos[idx] = np.arange(len(idx))
c = idx // N; s = idx % N
p = np.ones(len(idx)) / len(idx)
# backward iteration: q(v) = prob of staying alive n more steps from v
q = np.ones(len(idx)); r = []
for n in range(400):
    new = np.zeros(len(idx))
    for f in (0, 1):
        full = s | (f << k)
        w = pos[(1 - c) * N + ((((full << 1) | c) ^ (full | (full >> 1))) & M)]
        ok = w >= 0
        new[ok] += 0.5 * q[w[ok]]
    r.append(new.max() / q.max()); q = new
print(f"k={k}: per-step survival factor outside the trap under coin flips: {r[-1]:.5f} (half-life {np.log(0.5)/np.log(r[-1]):.0f} steps)")
