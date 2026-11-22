"""Sideways version: each COLUMN as a set of natural numbers.
Column -k as a function of time is  f(t) = sum over m in C_k of C(t, m) mod 2  (m a submask of t).
Rule 30 read leftward:  col_{k+1}(t) = col_k(t+1) xor (col_k(t) or col_{k-1}(t)),  which becomes
    C_{k+1} = (C_k - 1)  xor  C_{k-1}  xor  (C_k OR-product C_{k-1})
(subtract one from every element and drop -1; OR-product = m | n over all pairs, mod 2).
A column that is zero before time T has all its elements >= T.  Checks on random finite seeds."""
import random, sys
N = 256
def mahler(f):                       # f: list of N bits -> set of m with odd coefficient
    a = f[:]
    b = 1
    while b < N:
        for m in range(N):
            if m & b: a[m] ^= a[m ^ b]
        b <<= 1
    return {m for m in range(N) if a[m]}
def orprod(A, B):
    out = set()
    for m in A:
        for n in B:
            r = m | n
            if r < N: out ^= {r}
    return out
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
allok = True; minok = True
for trial in range(20):
    w = random.randint(1, 12); v = random.randint(0, 12)
    cur = {i for i in range(-w, v + 1) if random.random() < 0.5} | {-w}
    K = 40
    cols = [[0] * N for _ in range(K + 1)]
    for t in range(N):
        for k in range(K + 1): cols[k][t] = 1 if -k in cur else 0
        cur = {i for i in range(min(cur) - 1, max(cur) + 2) if ((i - 1) in cur) != ((i in cur) or ((i + 1) in cur))}
    C = [mahler(c) for c in cols]
    for k in range(1, K):
        pred = {m - 1 for m in C[k] if m >= 1} ^ C[k - 1] ^ orprod(C[k], C[k - 1])
        lim = N - 1
        if {m for m in pred if m < lim} != {m for m in C[k + 1] if m < lim}: allok = False
    for k in range(w + 1, K + 1):
        if min(C[k]) != k - w: minok = False
        x = k - w
        if ((x + 1) in C[k]) != (x % 2 == 1) and k >= w + 2: minok = minok and False
print("set recurrence holds on 20 random finite seeds:", allok)
print("smallest element of column -k is exactly k - w, and (min + 1) is present exactly when min is odd:", minok)
# what the alternating column looks like: it is the single number 1
print("alternating column 0,1,0,1,... as a set:", sorted(mahler([t & 1 for t in range(N)])))
print("constant column 1,1,1,... as a set:", sorted(mahler([1] * N)))
