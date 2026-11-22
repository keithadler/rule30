"""Rule 30 as a tower of sets of natural numbers.
Diagonal d (counted from the right edge) is the cell at position v + t - d at time t; call it G_d(t).
The rule reads  G_d(t+1) = G_d(t) xor (G_{d-1}(t) or G_{d-2}(t)).
Write G_d(t) = sum over m in A_d of C(t, m) mod 2  (C(t,m) is odd exactly when m is a submask of t).
Then  A_d = [seed bit]{0}  xor  ( A_{d-1} xor A_{d-2} xor (A_{d-1} OR-product A_{d-2}) ) + 1
where the OR-product takes m | n over all pairs (mod 2) and "+1" adds one to every element."""
import sys
def orprod(A, B):
    out = set()
    for m in A:
        for n in B:
            out ^= {m | n}
    return out
def tower(seedbits, D):
    # seedbits[d] = cell at position v - d at time 0, d = 0 is the rightmost one (must be 1)
    A = []
    for d in range(D + 1):
        a1 = A[d - 1] if d >= 1 else set()
        a2 = A[d - 2] if d >= 2 else set()
        rhs = a1 ^ a2 ^ orprod(a1, a2)
        cur = {m + 1 for m in rhs}
        if d < len(seedbits) and seedbits[d]: cur ^= {0}
        A.append(cur)
    return A
def G(A, t): return sum(1 for m in A if m & t == m) & 1
if __name__ == "__main__":
    D = int(sys.argv[1])
    A = tower([1], D)                       # single cell
    # verify against a direct simulation
    row = {0}; ok = True
    for t in range(D + 1):
        for d in range(0, D + 1):
            if ((t - d) in row) != bool(G(A[d], t)): ok = False
        row = {i for i in range(min(row) - 1, max(row) + 2) if ((i - 1) in row) != ((i in row) or ((i + 1) in row))}
    print("matches direct simulation on times and diagonals 0..%d:" % D, ok)
    print(" d  size  min  max   elements (if few)")
    for d in range(D + 1):
        a = sorted(A[d])
        print(f"{d:2d} {len(a):5d} {a[0] if a else '-':>4} {a[-1] if a else '-':>4}   {a if len(a) <= 14 else str(a[:8])[:-1] + ', ...'}")
