"""SAT search for periodic Rule 30 backgrounds: a state s on the ring Z_P with s_m = s_0 after m steps (m even) such that site 0 alternates
0,1,0,1,... over the m steps, and the state has minimal spatial period exactly P. Usage: ether_sat.py Pmin Pmax mmax"""
import sys, time
from pysat.solvers import Cadical153
def divisors(P): return [d for d in range(1, P) if P % d == 0]
def solve(P, m, want_all=False):
    nv = [0]
    def new(): nv[0] += 1; return nv[0]
    x = [[new() for _ in range(P)] for _ in range(m + 1)]
    cl = []
    for t in range(m):
        for i in range(P):
            l, c, r, y = x[t][(i - 1) % P], x[t][i], x[t][(i + 1) % P], x[t + 1][i]
            o = new(); cl += [[-c, o], [-r, o], [c, r, -o]]          # o = c | r
            cl += [[-y, l, o], [-y, -l, -o], [y, -l, o], [y, l, -o]]   # y = l ^ o
    for i in range(P): cl += [[-x[m][i], x[0][i]], [x[m][i], -x[0][i]]]  # s_m = s_0
    for t in range(m + 1): cl.append([x[t][0]] if t % 2 else [-x[t][0]])  # site 0 alternates 0,1,0,1
    for d in divisors(P):                                              # not invariant under rotation by d
        diffs = []
        for i in range(P):
            a, b = x[0][i], x[0][(i + d) % P]; z = new(); diffs.append(z)
            cl += [[-z, a, b], [-z, -a, -b]]                          # z -> a != b  (z <= xor)
        cl.append(diffs)
    s = Cadical153(bootstrap_with=cl); r = s.solve()
    if not r: return None
    mod = set(v for v in s.get_model() if v > 0)
    return [int(x[0][i] in mod) for i in range(P)]
def true_cycle_len(state):
    P = len(state); s = tuple(state); n = 0
    while True:
        s = tuple(s[(k - 1) % P] ^ (s[k] | s[(k + 1) % P]) for k in range(P)); n += 1
        if s == tuple(state): return n
        if n > 5000: return None
if __name__ == "__main__":
    Pmin, Pmax, mmax = map(int, sys.argv[1:4])
    for P in range(Pmin, Pmax + 1):
        t = time.time(); found = {}
        for m in range(2, mmax + 1, 2):
            st = solve(P, m)
            if st is not None: found[m] = (true_cycle_len(st), "".join(map(str, st)))
        print(f"P={P}: " + (", ".join(f"m={m} -> cycle {v[0]}" for m, v in found.items()) if found else "none") + f"  ({time.time()-t:.0f}s)", flush=True)
