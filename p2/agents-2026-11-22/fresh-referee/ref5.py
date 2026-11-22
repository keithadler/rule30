import itertools
def clos(s, n):
    S = {s}; fr = [s]
    while fr:
        A, B = fr.pop()
        for a in (0, 1):
            Ae = A + (a,)
            q = (tuple(Ae[t + 1] ^ (A[t] | B[t]) for t in range(n + 1)), A)
            if q not in S: S.add(q); fr.append(q)
    return S
for n in (2, 3, 4):
    allc = list(itertools.product((0, 1), repeat=n + 1))
    sizes = set(); inter = None; un = set()
    for A in allc:
        for B in allc:
            S = clos((A, B), n); sizes.add(len(S)); un |= S
            inter = S if inter is None else inter & S
    valid = sum(1 for A in allc for B in allc if all(not B[t] or A[t] != B[t + 1] for t in range(n)))
    print('n', n, 'total', 4 ** (n + 1), 'closure sizes over all starts', sorted(sizes), 'common core', len(inter), 'union', len(un), 'pairs passing the one-step consistency test', valid)
