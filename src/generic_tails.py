"""What do the forced left halves WITHOUT a periodic tail look like? Samples right halves of width w for the period-2 traces, computes the left half to depth N, and measures
density of ones by window, compressibility, and how much of it sits in windows that locally match the 7-ether or 155-ether."""
import subprocess, zlib, random, sys, collections
from concurrent.futures import ThreadPoolExecutor
import numpy as np
from tails_scan import scan
w = int(sys.argv[1]); nsamp = int(sys.argv[2]); N = 1700
periodic = {tr: {R for R, _ in scan(tr, w)} for tr in (2, 3)}
random.seed(7)
def Lbits(args):
    tr, R = args
    s = subprocess.check_output(["./forced_big", "L", str(tr), str(w), str(R), str(N)]).decode().strip()
    return tr, R, np.frombuffer(s.encode(), dtype=np.uint8) - 48
def local_period_frac(L, per, win=3 * 155 if False else None):
    # fraction of depths k (500..N-per*3) lying in a window of length 3*per that is exactly per-periodic
    n = len(L); ok = np.zeros(n, bool)
    eq = (L[:-per] == L[per:])                                  # eq[k] = L[k]==L[k+per]
    run = 0
    for k in range(len(eq)):
        run = run + 1 if eq[k] else 0
        if run >= 2 * per: ok[k - run + 1:k + per + 1] = True
    return ok[500:].mean()
jobs = []
for tr in (2, 3):
    pool = [R for R in range(1 << w) if R not in periodic[tr]]
    jobs += [(tr, R) for R in random.sample(pool, nsamp)]
    jobs += [(tr, R) for R in random.sample(sorted(periodic[tr]), min(nsamp // 10, len(periodic[tr])))]
with ThreadPoolExecutor(10) as ex: rows = list(ex.map(Lbits, jobs))
rec = []
for tr, R, L in rows:
    tail = L[500:]; dens = tail.mean()
    comp = len(zlib.compress(np.packbits(tail).tobytes(), 9)) / len(np.packbits(tail).tobytes())
    d1, d2 = L[500:1100].mean(), L[1100:].mean()
    rec.append((tr, R, R in periodic[tr], dens, comp, abs(d1 - d2), local_period_frac(L, 7), local_period_frac(L, 155)))
A = np.array([(r[3], r[4], r[5], r[6], r[7]) for r in rec]); per = np.array([r[2] for r in rec])
for name, m in (("non-periodic tails", ~per), ("periodic tails (control)", per)):
    a = A[m]
    print(f"{name}: n={m.sum()}  density of ones: mean {a[:,0].mean():.3f}, sd {a[:,0].std():.3f}, range {a[:,0].min():.3f}..{a[:,0].max():.3f}"
          f" | zlib ratio mean {a[:,1].mean():.3f} (min {a[:,1].min():.3f}) | density drift between depth halves: mean {a[:,2].mean():.3f}"
          f" | frac of depths inside exact period-7 windows: mean {a[:,3].mean():.3f} max {a[:,3].max():.3f}; period-155: mean {a[:,4].mean():.4f} max {a[:,4].max():.3f}")
np_ = ~per
print("non-periodic outliers (lowest zlib ratio, highest ether-window fraction):")
idx = np.argsort(A[np_][:, 1])[:5]; sub = [r for r, p in zip(rec, per) if not p]
for i in idx: r = sub[i]; print(f"  tr={r[0]} R={r[1]} dens={r[3]:.3f} zlib={r[4]:.3f} period7-frac={r[6]:.3f} period155-frac={r[7]:.4f}")
idx = np.argsort(-A[np_][:, 3])[:5]
for i in idx: r = sub[i]; print(f"  tr={r[0]} R={r[1]} dens={r[3]:.3f} zlib={r[4]:.3f} period7-frac={r[6]:.3f} period155-frac={r[7]:.4f}")
