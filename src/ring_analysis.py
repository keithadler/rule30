import numpy as np, matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.stats import spearmanr, linregress
seed = [tuple(map(int, l.split()[1:])) for l in open("results/ring_seed.txt") if "too-long" not in l]
allr = [tuple(map(int, l.split()[1:])) for l in open("results/ring_all.txt")]
S = np.array(seed, float)           # N, t, p
A = np.array(allr, float)           # N, t, p, count
fig, ax = plt.subplots(1, 3, figsize=(17, 5))
# 1: t vs p log-log
m = (A[:,1] > 0) & (A[:,2] > 0)
sc = ax[0].scatter(A[m,2], A[m,1], c=A[m,0], s=np.clip(np.log1p(A[m,3]),1,8)*3, cmap="viridis", alpha=.5)
ms = (S[:,1] > 0)
ax[0].scatter(S[ms,2], S[ms,1], c="red", marker="x", s=30, label="single seed N=3..40")
x = np.logspace(0, 8, 50); ax[0].plot(x, 1.5*x, "k--", label="t = 1.5 p"); ax[0].plot(x, x, "k:", label="t = p")
ax[0].set_xscale("log"); ax[0].set_yscale("log"); ax[0].set_xlabel("period p"); ax[0].set_ylabel("transient t"); ax[0].legend(); plt.colorbar(sc, ax=ax[0], label="ring width N")
ax[0].set_title("every state, N=3..24 (colored) + single seed (red)")
# 2: ratio t/p vs p
r = A[m,1]/A[m,2]
ax[1].scatter(A[m,2], r, c=A[m,0], s=6, alpha=.4, cmap="viridis")
ax[1].scatter(S[ms,2], S[ms,1]/S[ms,2], c="red", marker="x", s=30)
ax[1].axhline(1.5, color="k", ls="--"); ax[1].set_xscale("log"); ax[1].set_yscale("log"); ax[1].set_xlabel("period p"); ax[1].set_ylabel("t / p"); ax[1].set_title("ratio vs period: does it drift?")
# 3: per-N extremes
Ns = sorted(set(A[:,0]))
mt = [A[A[:,0]==n,1].max() for n in Ns]; mp = [A[A[:,0]==n,2].max() for n in Ns]
ax[2].semilogy(Ns, mt, "o-", label="max transient (all states)"); ax[2].semilogy(Ns, mp, "s-", label="max period (all states)")
ax[2].semilogy(S[:,0], np.maximum(S[:,1],1), "r.-", label="seed transient"); ax[2].semilogy(S[:,0], S[:,2], "m.-", label="seed period")
ax[2].set_xlabel("N"); ax[2].legend(); ax[2].set_title("growth with ring width")
plt.tight_layout(); plt.savefig("results/ring_transient_vs_period.png", dpi=110)
# stats (weighted by state count for the exhaustive set; unique (t,p) points for slope)
lt, lp = np.log(A[m,1]), np.log(A[m,2])
sl = linregress(lp, lt)
print(f"exhaustive unique (t,p) points: {m.sum()}; log t vs log p slope {sl.slope:.3f} r={sl.rvalue:.3f}; spearman {spearmanr(lp,lt)[0]:.3f}")
w = A[m,3]; ratio = A[m,1]/A[m,2]
order = np.argsort(ratio); cw = np.cumsum(w[order])/w.sum()
print("state-weighted t/p quantiles 10/50/90%:", [float(ratio[order][np.searchsorted(cw,q)]) for q in (.1,.5,.9)])
ss = linregress(np.log(S[ms,2]), np.log(S[ms,1])); print(f"single seed (N<=40): slope {ss.slope:.3f} r={ss.rvalue:.3f}; median t/p {np.median(S[ms,1]/S[ms,2]):.4f}, max {np.max(S[ms,1]/S[ms,2]):.3f}")
# drift of median ratio by decade of p
for lo in range(0, 8):
    sel = m & (A[:,2] >= 10**lo) & (A[:,2] < 10**(lo+1))
    if sel.sum() > 5:
        rr = A[sel,1]/A[sel,2]; ww = A[sel,3]; o = np.argsort(rr); c = np.cumsum(ww[o])/ww.sum()
        print(f"p in [1e{lo},1e{lo+1}): {sel.sum():6d} pts, weighted median t/p = {rr[o][np.searchsorted(c,.5)]:.4f}, max t/p = {rr.max():.2f}")
