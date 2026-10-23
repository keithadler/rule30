import numpy as np, re
from scipy.stats import linregress
rows = [l.split() for l in open("results/tmin_table.txt") if re.match(r"^\d+\s", l)]
A = np.array([int(r[0]) for r in rows]); D = np.array([[int(x) for x in r[1:]] for r in rows], float)   # offsets T-A
P = np.arange(1, D.shape[1] + 1)
print("rows A =", A.tolist())
# does the offset depend on A at fixed p?  slope of offset vs A per p, and overall regression on (p, A)
X = np.column_stack([np.ones(D.size), np.tile(P, len(A)), np.repeat(A, len(P))]); y = D.ravel()
beta, res, *_ = np.linalg.lstsq(X, y, rcond=None); r2 = 1 - ((y - X @ beta)**2).sum() / ((y - y.mean())**2).sum()
cov = np.linalg.inv(X.T @ X) * ((y - X @ beta)**2).sum() / (len(y) - 3); se = np.sqrt(np.diag(cov))
print(f"offset = {beta[0]:.2f} + {beta[1]:.3f}*p + {beta[2]:.3f}*A   (se {se[1]:.3f}, {se[2]:.3f}); R^2 = {r2:.3f}")
print(f"  A coefficient is {beta[2]/se[2]:.1f} standard errors from 0")
m = D[:, 1:].mean(0)   # mean over A for p>=2
sl = linregress(P[1:], m); print(f"mean-over-A offset vs p (p=2..16): slope {sl.slope:.3f}, intercept {sl.intercept:.2f}, r={sl.rvalue:.3f}")
print("ratio offset/p for p=8,12,16 (all A):", [round(float(np.mean(D[:, p-1] / p)), 2) for p in (8, 12, 16)])
res_ = D - (beta[0] + beta[1]*P[None, :] + beta[2]*A[:, None]); print(f"residual sd {res_.std():.2f}, offsets range at p=16: {D[:,15].min():.0f}-{D[:,15].max():.0f}")
# sublinear check: fit offset ~ p^k on mean over A
k = linregress(np.log(P[1:]), np.log(m)); print(f"power fit offset ~ p^{k.slope:.2f} (r={k.rvalue:.3f})")
