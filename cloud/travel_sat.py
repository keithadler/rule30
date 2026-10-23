"""Search for traveling periodic backgrounds of Rule 30 with an alternating site.
A state x on the ring Z_P is a background if F^tau(x) = x shifted by s (x_tau(i) = x_0(i+s)), has minimal spatial period P, is nonzero, and
the site-0 time series over the whole cycle alternates 0,1,0,1 (cycle length m = tau * P / gcd(P, s), even).
Usage: travel_sat.py   (scans the family P = k*d, s = -j*d for tau in 1,2) or travel_sat.py check P tau s"""
import sys, math, time
from pysat.solvers import Cadical153
def solve(P, tau, s):
    g = math.gcd(P, s % P) if s % P else P; J = P // g if s % P else 1
    nv = [0]
    def new(): nv[0] += 1; return nv[0]
    cl = []
    X = [[new() for _ in range(P)] for _ in range(tau + 1)]
    for t in range(tau):
        for i in range(P):
            l, c, r, y = X[t][(i - 1) % P], X[t][i], X[t][(i + 1) % P], X[t + 1][i]
            o = new(); cl += [[-c, o], [-r, o], [c, r, -o], [-y, l, o], [-y, -l, -o], [y, -l, o], [y, l, -o]]
    for i in range(P): cl += [[-X[tau][i], X[0][(i + s) % P]], [X[tau][i], -X[0][(i + s) % P]]]
    def neq(a, b): cl.extend([[a, b], [-a, -b]])
    for j in range(J):                                   # site 0 alternates over the full cycle: a_{tau*j+r} = x_r(j*s)
        pos = (j * s) % P
        for r in range(tau - 1): neq(X[r + 1][pos], X[r][pos])
        neq(X[0][((j + 1) * s) % P], X[tau - 1][pos])
    cl.append([X[0][i] for i in range(P)])
    for d in [d for d in range(1, P) if P % d == 0]:     # minimal spatial period P
        diffs = []
        for i in range(P):
            a, b = X[0][i], X[0][(i + d) % P]; z = new(); diffs.append(z); cl += [[-z, a, b], [-z, -a, -b]]
        cl.append(diffs)
    sol = Cadical153(bootstrap_with=cl)
    if not sol.solve(): return None
    mod = set(v for v in sol.get_model() if v > 0); return [int(X[0][i] in mod) for i in range(P)]
def verify(st, tau, s):
    P = len(st); x = tuple(st); T = [x]
    for _ in range(tau): x = tuple(x[(k - 1) % P] ^ (x[k] | x[(k + 1) % P]) for k in range(P)); T.append(x)
    ok = all(T[tau][i] == st[(i + s) % P] for i in range(P))
    # full cycle and alternation
    cyc = [tuple(st)]; y = tuple(st)
    while True:
        y = tuple(y[(k - 1) % P] ^ (y[k] | y[(k + 1) % P]) for k in range(P))
        if y == cyc[0]: break
        cyc.append(y)
        if len(cyc) > 20000: return False, None
    m = len(cyc); alt = [k for k in range(P) if m % 2 == 0 and all(cyc[t][k] != cyc[(t + 1) % m][k] for t in range(m))]
    return ok and len(alt) > 0, (m, len(alt))
if __name__ == "__main__":
    if sys.argv[1] == "check":
        P, tau, s = map(int, sys.argv[2:5]); st = solve(P, tau, s); print(P, tau, s, "->", None if st is None else verify(st, tau, s)); sys.exit()
    dmax, kmax = int(sys.argv[1]), int(sys.argv[2]); part, nparts = (int(sys.argv[3]), int(sys.argv[4])) if len(sys.argv) > 4 else (0, 1); found = []
    for tau in (1, 2):
        for d in range(2 + part, dmax + 1, nparts):
            for k in range(2, kmax + 1):
                P = k * d
                for j in range(1, k):
                    if math.gcd(j, k) != 1: continue
                    s = (-j * d) % P; st = solve(P, tau, s)
                    if st is not None:
                        v = verify(st, tau, s)
                        print(f"FOUND P={P} (d={d}, k={k}, j={j}) tau={tau} shift={s}: verified {v}", flush=True); found.append((P, tau, s, v))
    print("done; found", len(found))
