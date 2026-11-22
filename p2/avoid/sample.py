"""Random finite right halves of a given width: when do the first cells enter the main trap or a wall?
Also the coin-flip prediction: if cell 17 were fair coin flips, the chance of still being outside the main trap decays like lam^t."""
import sys, random, numpy as np
from collections import Counter
sys.path.insert(0, '../agents-2026-11-22/survivors')
from check import load
import os
sets = {}
for n in ("T35", "T2", "T25", "T2b", "T2c"):
    k, C = load(f"../agents-2026-11-22/survivors/cert_{n}.txt"); sets[n] = (k, (1 << k) - 1, C)
W = int(sys.argv[1]); cnt = int(sys.argv[2]); TM = int(sys.argv[3]); random.seed(int(sys.argv[4]))
res = Counter(); times = []
for _ in range(cnt):
    ph = random.getrandbits(1); row = random.getrandbits(W) | (1 << (W - 1)); ent = None
    for t in range(TM):
        c = (t + ph) & 1
        for n, (k, M, C) in sets.items():
            if (c, row & M) in C: ent = (n, t); break
        if ent: break
        row = ((row << 1) | c) ^ (row | (row >> 1)); row >>= 0
        row &= (1 << (W + t + 3)) - 1
    res[ent[0] if ent else 'none'] += 1
    if ent: times.append(ent[1])
times.sort()
print(f"width {W}, {cnt} random right halves, up to {TM} steps:", dict(res))
print("  entry time: median", times[len(times)//2], " 99th percentile", times[int(len(times)*0.99)], " max", times[-1])
