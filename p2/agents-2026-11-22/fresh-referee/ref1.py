import random, sys
random.seed(20261121)
def wstep(R, b, a, m):
    # window cols 1..m as bits 0..m-1; b = col 0, a = col m+1
    full = R | (a << m)
    return (((R << 1) | b) ^ (R | (full >> 1))) & ((1 << m) - 1)
def w2i(u): return sum(1 << i for i, c in enumerate(u) if c == '1')
def closure(start, m, ph=0):
    S = {(ph, start)}; fr = [(ph, start)]
    while fr:
        p, R = fr.pop()
        for a in (0, 1):
            q = (p ^ 1, wstep(R, p, a, m))
            if q not in S: S.add(q); fr.append(q)
    return S
def naive(cells, T, ph=0):
    # independent list-based simulator of right half with col0 = (t+ph)%2; returns col1..k history
    x = list(cells) + [0] * (T + 3)
    hist = []
    for t in range(T):
        hist.append(x[:40])
        b = (t + ph) & 1
        y = [0] * len(x)
        for k in range(len(x)):
            l = b if k == 0 else x[k - 1]
            r = x[k + 1] if k + 1 < len(x) else 0
            y[k] = l ^ (x[k] | r)
        x = y
    return hist
def analyse(u, label):
    m = len(u); s = w2i(u)
    S = closure(s, m)
    print(label, 'm', m, 'closure size', len(S))
    # single-step subset construction
    cur = frozenset([s]); p = 0; seen = {}; seq = []
    while (p, cur) not in seen:
        seen[(p, cur)] = len(seq); seq.append((p, cur))
        nxt = set()
        for R in cur:
            for a in (0, 1): nxt.add(wstep(R, p, a, m))
        cur = frozenset(nxt); p ^= 1
    pre = seen[(p, cur)]; per = len(seq) - pre
    print('  subset seq preperiod', pre, 'period', per, 'max subset size', max(len(c) for _, c in seq))
    # which columns are determined at all times, and their period from time 0
    T = len(seq)
    def colval(t, k):
        while t >= T: t -= per
        vs = {(R >> (k - 1)) & 1 for R in seq[t][1]}
        return vs.pop() if len(vs) == 1 else None
    det = [k for k in range(1, m + 1) if all(colval(t, k) is not None for t in range(T))]
    print('  columns determined forever:', det)
    for k in det:
        col = [colval(t, k) for t in range(T + 4 * per)]
        # minimal exact period from time 0, and minimal eventual period
        pe = next((q for q in range(1, 200) if all(col[t] == col[t + q] for t in range(len(col) - q))), None)
        ev = next((q for q in range(1, 200) if all(col[t] == col[t + q] for t in range(pre + 50, len(col) - q))), None)
        print('   col', k, 'exact period from t0:', pe, ' eventual period:', ev)
    e = [colval(t, 1) for t in range(0, 120, 2)]
    print('  e =', ''.join('?' if v is None else str(v) for v in e))
    return S, e
words = [('00000101000001011100', 'W20'), ('0111100110011011010000101011110100', 'W34'), ('100110010011000100101011100000', 'W30')]
for u, lab in words:
    S, e = analyse(u, lab)
    bad = 0; N = 300; T = 1200
    for tr in range(N):
        L = random.choice([0, 1, 5, 30, 100, 300])
        mode = tr % 4
        if mode == 0: ext = [random.randint(0, 1) for _ in range(L)]
        elif mode == 1: ext = [1] * L
        elif mode == 2: ext = [int(random.random() < 0.1) for _ in range(L)]
        else: ext = [int(random.random() < 0.9) for _ in range(L)]
        h = naive([int(c) for c in u] + ext, T)
        ee = [h[t][0] for t in range(0, T, 2)]
        # compare with forced e, extended periodically
        want = [e[i] if i < len(e) else None for i in range(len(ee))]
        if any(w is not None and w != v for w, v in zip(want, ee)): bad += 1
        # eventual periodicity of full e in sim (period 1 for W20/W30 in double steps => 2-periodic? e alternates: period 2; W34: 7)
        q = 7 if lab == 'W34' else 2
        if any(ee[i] != ee[i + q] for i in range(60, len(ee) - q)): bad += 1
    print('  random continuation violations:', bad, 'of', N)
