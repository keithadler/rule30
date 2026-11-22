import random
random.seed(5)
# left window: L[0]=col -1 ... L[m-1]=col -m ; col 0 = phase bit c (alternating), col -m-1 adversarial a
def lstep(L, c, a):
    m = len(L); out = []
    for j in range(m):
        left = a if j == m - 1 else L[j + 1]
        right = c if j == 0 else L[j - 1]
        out.append(left ^ (L[j] | right))
    return tuple(out)
for m in (4, 8, 11):
    worst = 0
    for tr in range(6):
        s = (tr & 1, tuple(random.randint(0, 1) for _ in range(m)))
        if tr == 0: s = (0, (0,) * m)
        S = {s}; fr = [s]
        while fr:
            p, L = fr.pop()
            for a in (0, 1):
                q = (p ^ 1, lstep(L, p, a))
                if q not in S: S.add(q); fr.append(q)
        worst = max(worst, 2 ** (m + 1) - len(S))
    print('left m', m, 'states missing from closure (max over 6 starts):', worst)
# sideways: window = (A(0..n), B(0..n)) two adjacent columns over n+1 times; new pair (A',A) with A'(t)=A(t+1)^(A(t)|B(t)), A(n+1) adversarial
for n in (3, 5):
    worst = 0
    for tr in range(6):
        s = (tuple(random.randint(0, 1) for _ in range(n + 1)), tuple(random.randint(0, 1) for _ in range(n + 1)))
        S = {s}; fr = [s]
        while fr:
            A, B = fr.pop()
            for a in (0, 1):
                Ae = A + (a,)
                q = (tuple(Ae[t + 1] ^ (A[t] | B[t]) for t in range(n + 1)), A)
                if q not in S: S.add(q); fr.append(q)
        worst = max(worst, 4 ** (n + 1) - len(S))
    print('sideways n', n, 'states missing:', worst)
