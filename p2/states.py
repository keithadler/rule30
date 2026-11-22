"""How many different 'states' does the right side have after its first n cells are fixed?
Two prefixes r, r' (cells 1..n) are the same state if, for every way of filling cells n+1..n+j,
column 1 at even times reads the same from time n on (as far as those cells decide it).
usage: states.py nmax j"""
import sys
NM, J = int(sys.argv[1]), int(sys.argv[2])
def e_bits(R, T):
    row = R; out = 0; k = 0
    for t in range(T):
        if t % 2 == 0: out |= (row & 1) << k; k += 1
        row = ((row << 1) | (t & 1)) ^ (row | (row >> 1))
    return out
print(" n  prefixes  distinct e so far  distinct states (j=%d)" % J)
for n in range(1, NM + 1):
    T = n + J                      # cells beyond n+J cannot reach column 1 before time n+J
    k0 = (n + 1) // 2              # e bits with index < k0 are fixed by the prefix alone
    seen_e = set(); states = set()
    for r in range(1 << n):
        sig = []
        for s in range(1 << J):
            eb = e_bits(r | (s << n), T)
            if s == 0: seen_e.add(eb & ((1 << k0) - 1))
            sig.append(eb >> k0)
        states.add(tuple(sig))
    print(f"{n:2d} {1<<n:9d} {len(seen_e):18d} {len(states):16d}", flush=True)
