import sys, math
from travel_sat import solve, verify
d, k, tau = map(int, sys.argv[1:4]); P = k * d; n = 0; found = 0
for j in range(1, k):
    if math.gcd(j, k) != 1: continue
    s = (-j * d) % P; n += 1; st = solve(P, tau, s)
    if st is not None:
        found += 1; print(f"FOUND P={P} d={d} k={k} j={j} tau={tau} shift={s} verified {verify(st, tau, s)}", flush=True)
print(f"done d={d} k={k} tau={tau}: {n} instances, {found} found")
