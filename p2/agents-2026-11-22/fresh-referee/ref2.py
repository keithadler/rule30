import random, sys, collections
random.seed(777)
def wstep(R, b, a, m):
    full = R | (a << m)
    return (((R << 1) | b) ^ (R | (full >> 1))) & ((1 << m) - 1)
def step(R, b): return ((R << 1) | b) ^ (R | (R >> 1))
def w2i(u): return sum(1 << i for i, c in enumerate(u) if c == '1')
def closure(start, m, ph=0):
    S = {(ph, start)}; fr = [(ph, start)]
    while fr:
        p, R = fr.pop()
        for a in (0, 1):
            q = (p ^ 1, wstep(R, p, a, m))
            if q not in S: S.add(q); fr.append(q)
    return S
# empty right half at t=4096
R = 0
for t in range(4096): R = step(R, t & 1)
u = ''.join(str((R >> k) & 1) for k in range(18))
print('empty right half t=4096 cols1..18:', u, u == '000111101011111101')
for m in (18,):
    K = closure(R & ((1 << m) - 1), m)
    print('m', m, '|K| =', len(K), 'even', sum(1 for p, _ in K if p == 0))
m = 18
ev = [r for p, r in K if p == 0]
succ = {}
for r in ev:
    s = set()
    for a in (0, 1):
        r1 = wstep(r, 0, a, m)
        for b in (0, 1): s.add(wstep(r1, 1, b, m))
    succ[r] = frozenset(s)
# block-code factor NFA: states = (block index, position) ; blocks as binary
def gb(g): return ''.join('1' + '0' * (int(c) - 1) for c in g)
blocks = [gb(g) for g in ['5', '3555', '353555', '35353555']]
bst = [(i, j) for i, b in enumerate(blocks) for j in range(len(b))]
def bnext(st, bit):
    out = set()
    for (i, j) in st:
        if int(blocks[i][j]) == bit:
            if j + 1 < len(blocks[i]): out.add((i, j + 1))
            else: out.update((k, 0) for k in range(len(blocks)))
    return frozenset(out)
# exact inclusion L(K) subset Factors: product subset BFS
A0 = frozenset(ev); B0 = frozenset(bst)
seen = {(A0, B0)}; fr = [(A0, B0)]; ok = True; nA = set([A0])
while fr:
    A, B = fr.pop()
    for bit in (0, 1):
        A2 = frozenset(x for r in A if (r & 1) == bit for x in succ[r])
        if not A2: continue
        # A2 nonempty means word extendable by bit (bit was readable): actually word read iff some r in A has bit
        B2 = bnext(B, bit)
        if not B2: ok = False; print('INCLUSION FAILS'); break
        if (A2, B2) not in seen: seen.add((A2, B2)); fr.append((A2, B2)); nA.add(A2)
print('L(K) subset of block factor language (exact):', ok, 'product states', len(seen), 'K-subsets', len(nA))
# reverse inclusion (not claimed as proved, but check equality): Factors subset L(K)
seen = {(B0, A0)}; fr = [(B0, A0)]; ok2 = True
while fr and ok2:
    B, A = fr.pop()
    for bit in (0, 1):
        B2 = bnext(B, bit)
        if not B2: continue
        if not any((r & 1) == bit for r in A): ok2 = False; break
        A2 = frozenset(x for r in A if (r & 1) == bit for x in succ[r])
        if (B2, A2) not in seen: seen.add((B2, A2)); fr.append((B2, A2))
print('block factor language subset of L(K) (exact):', ok2)
# word counts
def count(n):
    cur = {A0: 1}
    for _ in range(n):
        nx = collections.Counter()
        for A, c in cur.items():
            for bit in (0, 1):
                if any((r & 1) == bit for r in A):
                    nx[frozenset(x for r in A if (r & 1) == bit for x in succ[r])] += c
        cur = nx
    return sum(cur.values())
print('word counts n=30,44,60,80:', [count(n) for n in (30, 44, 60, 80)])
# real runs: finite right halves, long; gaps after start-up; look for 3,5,3 late
def gaps_run(R, T, skip):
    ones = []
    for t in range(T):
        if t % 2 == 0 and (R & 1) and t >= skip: ones.append(t // 2)
        R = step(R, t & 1)
    return [b - a for a, b in zip(ones, ones[1:])]
tot = collections.Counter(); between = collections.Counter(); outside = 0; first353 = None
for tr in range(40):
    w = random.choice([0, 1, 5, 12, 20, 40])
    R0 = random.getrandbits(w) if w else 0
    g = gaps_run(R0, 12000, 4000)
    tot.update(g)
    if set(g) <= {3, 5}:
        idx = [i for i, x in enumerate(g) if x == 3]
        for a, b in zip(idx, idx[1:]): between[b - a - 1] += 1
    else: outside += 1
print('late gaps histogram', dict(tot), 'runs not in {3,5}:', outside)
print('number of 5s between consecutive 3s (late, t>=4000):', sorted(between.items())[:12])
