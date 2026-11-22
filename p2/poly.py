"""Left columns as polynomials over GF(2) in the bits of e, reduced by a rule saying which
distances between two ones of e are impossible.  usage: poly.py mode K
mode: no11 | ge3 | g35 (gaps 3 or 5, 3s isolated: pairwise distances must be sums of such gaps)"""
import sys
mode = sys.argv[1]; K = int(sys.argv[2])
NE = K + 6
# allowed distances between two ones
if mode == "no11": ok = lambda d: d >= 2
elif mode == "ge3": ok = lambda d: d >= 3
else:
    reach = {0: {0}}        # distances reachable as sums of gaps 5 and isolated 3 (no two 3s adjacent)
    allowed = set()
    # states: last gap was 3 or not
    fr = {(0, False)}
    seen = set(fr)
    while fr:
        nf = set()
        for d, l3 in fr:
            for g in (5, 3):
                if g == 3 and l3: continue
                nd = d + g
                if nd <= NE and (nd, g == 3) not in seen:
                    seen.add((nd, g == 3)); nf.add((nd, g == 3))
        fr = nf
    allowed = {d for d, _ in seen}
    ok = lambda d: d in allowed
def red(m):                 # monomial = sorted tuple of e indices; 0 if two ones at an impossible distance
    for a in range(len(m)):
        for b in range(a + 1, len(m)):
            if not ok(m[b] - m[a]): return None
    return m
def mul(P, Q):
    out = set()
    for p in P:
        for q in Q:
            m = red(tuple(sorted(set(p) | set(q))))
            if m is not None: out ^= {m}
    return out
ONE = {()}
NT = K + 4
# column 0 and column -1 at times 0..NT
c = [ONE if t & 1 else set() for t in range(NT + 1)]
a = [ONE if t & 1 else (ONE ^ {(t // 2,)}) for t in range(NT + 1)]
prev, cur = c, a
print("mode", mode, " depth: degree / monomials of the time-0 cell (and time-1 cell)")
for k in range(1, K + 1):
    d0 = max((len(m) for m in cur[0]), default=-1); d1 = max((len(m) for m in cur[1]), default=-1)
    print(f"k={k:2d}  t0: deg {d0} mons {len(cur[0]):5d}   t1: deg {d1} mons {len(cur[1]):5d}")
    n = len(cur) - 1
    nxt = [cur[t + 1] ^ cur[t] ^ prev[t] ^ mul(cur[t], prev[t]) for t in range(n)]
    prev, cur = cur, nxt
