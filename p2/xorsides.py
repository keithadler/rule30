"""XOR the two sides of a configuration whose center column alternates.
Build (forced left half, right half R), evolve it, and at each time compare x(-k) with x(k+d)."""
import sys, random
from megacheck import forced_left
N = int(sys.argv[1]); T = int(sys.argv[2]); K = int(sys.argv[3]); random.seed(int(sys.argv[4]) if len(sys.argv) > 4 else 1)
offs = range(-4, 5)
agree = {(par, d): [0, 0] for par in (0, 1) for d in offs}
perk = {}            # (parity, d, k) -> [agree, total] for small k
for trial in range(6):
    Rbits = random.getrandbits(40) | 1
    # megacheck's R has cell 1 as bit 0
    L = forced_left(Rbits, 0, N)                 # L[k-1] = cell at depth k, time 0
    cells = {}
    for k in range(1, N + 1):
        if L[k - 1]: cells[-k] = 1
    for j in range(40):
        if (Rbits >> j) & 1: cells[j + 1] = 1
    # row as dict is slow; use a big int with offset N+T
    OFF = N + T + 5
    row = 0
    for i in cells: row |= 1 << (i + OFF)
    get = lambda r, i: (r >> (i + OFF)) & 1
    for t in range(T):
        assert get(row, 0) == (t & 1), (trial, t)
        if t >= T // 2:                           # cells within depth N - t are still exact on the left
            par = t & 1
            for d in offs:
                a = agree[(par, d)]
                for k in range(1, K + 1):
                    if k + d < 1: continue
                    same = get(row, -k) == get(row, k + d)
                    a[0] += same; a[1] += 1
                    if k <= 8:
                        p = perk.setdefault((par, d, k), [0, 0]); p[0] += same; p[1] += 1
        # Rule 30 with bit i+OFF = cell i: new(i) = x(i-1) ^ (x(i) | x(i+1))
        row = (row << 1) ^ (row | (row >> 1))
print("fraction of cells where x(-k) == x(k+d), k = 1..%d, times %d..%d, 6 right halves" % (K, T // 2, T - 1))
for par in (0, 1):
    print(" even times:" if par == 0 else " odd times: ", " ".join(f"d={d:+d}:{agree[(par,d)][0]/agree[(par,d)][1]:.3f}" for d in offs))
print("cells that agree or disagree every time (k <= 8):")
for (par, d, k), (a, n) in sorted(perk.items()):
    if a == 0 or a == n: print(f"  {'even' if par==0 else 'odd '} x(-{k}) {'==' if a==n else '!='} x({k+d})  ({n} samples)")
