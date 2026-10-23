"""Can a right half of radius <= w give a forced left half that is, beyond depth K and out to the cone edge T, a periodic Rule 30 background
(spatial period P, cycle length m, some site alternating)? The background is left free: one period of tail bits tied to a ring evolution that closes after m steps.
Usage: reach2.py P m tr w K T"""
import sys, time
from pysat.solvers import Cadical153
def build(P, m, tr, w, K, T):
    nv = [0]
    def new(): nv[0] += 1; return nv[0]
    cl = []
    def gate(l, c, r, y):
        o = new(); cl.extend([[-c, o], [-r, o], [c, r, -o], [-y, l, o], [-y, -l, -o], [y, -l, o], [y, l, -o]])
    # ring evolution (position order): y[t+1][i] = y[t][i-1] ^ (y[t][i] | y[t][i+1])
    Y = [[new() for _ in range(P)] for _ in range(m + 1)]
    for t in range(m):
        for i in range(P): gate(Y[t][(i - 1) % P], Y[t][i], Y[t][(i + 1) % P], Y[t + 1][i])
    for i in range(P): cl.extend([[-Y[m][i], Y[0][i]], [Y[m][i], -Y[0][i]]])
    alts = []
    for i in range(P):
        a = new(); alts.append(a)
        for t in range(m): cl.extend([[-a, Y[t][i], Y[t + 1][i]], [-a, -Y[t][i], -Y[t + 1][i]]])   # a -> site i flips every step
    cl.append(alts)
    for d in [d for d in range(1, P) if P % d == 0]:                                              # minimal spatial period P
        diffs = []
        for i in range(P):
            a_, b_ = Y[0][i], Y[0][(i + d) % P]; z = new(); diffs.append(z); cl.extend([[-z, a_, b_], [-z, -a_, -b_]])
        cl.append(diffs)
    # the configuration x_i^0, |i| <= T, and its cone
    X = {}
    for t in range(T + 1):
        for i in range(-(T - t), T - t + 1): X[t, i] = new()
    for t in range(T):
        for i in range(-(T - t - 1), T - t): gate(X[t, i - 1], X[t, i], X[t, i + 1], X[t + 1, i])
    for i in range(-T, T + 1):
        v = X[0, i]
        if i > w: cl.append([-v])
        elif i < -K:
            yy = Y[0][i % P]; cl.extend([[-v, yy], [v, -yy]])
    for t in range(T + 1):
        bit = (t & 1) if tr == 2 else 1 - (t & 1)
        cl.append([X[t, 0]] if bit else [-X[t, 0]])
    return cl, X, Y
def run(P, m, tr, w, K, T):
    cl, X, Y = build(P, m, tr, w, K, T)
    s = Cadical153(bootstrap_with=cl)
    if not s.solve(): return None
    mod = set(v for v in s.get_model() if v > 0)
    return sum(1 << (i - 1) for i in range(1, w + 1) if X[0, i] in mod)
if __name__ == "__main__":
    P, m, tr, w, K, T = map(int, sys.argv[1:7]); t = time.time()
    R = run(P, m, tr, w, K, T)
    print(f"P={P} m={m} tr={tr} w={w} K={K} T={T}: {'UNSAT' if R is None else 'SAT R=' + str(R)} ({time.time()-t:.0f}s)", flush=True)
