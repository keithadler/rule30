import collections, random
from ref2lib import *
def st(w, T, m):
    R = w2i(w)
    for t in range(T): R = step(R, t & 1)
    return R & ((1 << m) - 1)
def bits(R, m): return ''.join(str((R >> k) & 1) for k in range(m))
s20 = st('000001', 4096, 20); s34 = st('11011001', 8192, 34); s30 = st('10011001001', 8192, 30)
print(bits(s20, 20), bits(s34, 34), bits(s30, 30))
K = closure(st('', 4096, 20), 20); K2 = closure(s20, 20); K25 = closure(s34, 34); K30 = closure(s30, 30)
print(len(K), len(K2), len(K25), len(K30))
print('pairwise disjoint on m20 projection K,K2:', not (K & K2))
m20 = (1 << 20) - 1; m34 = (1 << 34) - 1; m30 = (1 << 30) - 1
for W in (12,):
    res = collections.Counter(); late = collections.Counter(); multi = 0; none = []
    for R0 in range(1 << W):
        R = R0; hit = None
        for t in range(9000):
            p = t & 1
            h = [n for n, c in (('gaps35', (p, R & m20) in K), ('wall2', (p, R & m20) in K2), ('wall25', (p, R & m34) in K25), ('wall2b', (p, R & m30) in K30)) if c]
            if h:
                if len(h) > 1: multi += 1
                hit = h[0]; break
            R = step(R, p)
        if hit: res[hit] += 1; late[hit] = max(late[hit], t)
        else: none.append(R0)
    print(W, dict(res), 'latest', dict(late), 'multi', multi, 'none', [bits(x, W) for x in none])
# long-run sanity for a sample: actual gaps in the late run agree with label
