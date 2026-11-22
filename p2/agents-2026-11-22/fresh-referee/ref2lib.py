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
