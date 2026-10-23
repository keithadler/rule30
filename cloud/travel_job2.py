import sys, math
from travel_sat import solve, verify
P, tau = map(int, sys.argv[1:3]); n = 0; found = 0
for k in range(1, 17):
    if k > 1 and P % k: continue
    for j in range(0, k) if k == 1 else range(1, k):
        if k > 1 and math.gcd(j, k) != 1: continue
        s = (-j * (P // k)) % P; n += 1; st = solve(P, tau, s)
        if st is not None:
            v = verify(st, tau, s); found += 1
            print(f"FOUND P={P} tau={tau} k={k} j={j} shift={s}: verified {v}", flush=True)
print(f"done P={P} tau={tau}: {n} instances, {found} found")
