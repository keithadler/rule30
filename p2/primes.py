import math
from megacheck import forced_left
N = 60000
sieve = bytearray([1]) * (N + 1); sieve[0] = sieve[1] = 0
for p in range(2, int(N ** 0.5) + 1):
    if sieve[p]: sieve[p * p::p] = bytearray(len(sieve[p * p::p]))
def report(name, bits, lo):
    # bits[n] in {0,1} for n in [lo, len); compare density at prime n with density at all n
    idx = range(lo, len(bits))
    tot = sum(1 for n in idx); ones = sum(bits[n] for n in idx)
    pt = sum(1 for n in idx if sieve[n]); po = sum(bits[n] for n in idx if sieve[n])
    p = ones / tot; z = (po - pt * p) / math.sqrt(pt * p * (1 - p))
    line = f"{name}: density {p:.4f} overall, {po/pt:.4f} at primes ({pt} primes), z = {z:+.2f}"
    # residues mod 3, 5, 7
    for m in (3, 5, 7):
        zs = []
        for r in range(m):
            t = sum(1 for n in idx if n % m == r); o = sum(bits[n] for n in idx if n % m == r)
            zs.append((o - t * p) / math.sqrt(t * p * (1 - p)))
        line += f" | mod {m} max |z| {max(abs(v) for v in zs):.2f}"
    print(line)
# 1. center column of the single-cell pattern
row = 1 << N; col = bytearray(N)
for t in range(N):
    col[t] = (row >> N) & 1
    row = (row << 1) ^ (row | (row >> 1)) if False else ((row >> 1) ^ (row | (row << 1)))
# check orientation: Rule 30 column starts 1,1,0,1,1,1,0,0,1,1
print("center column starts", list(col[:12]))
report("Rule 30 center column (single cell)", col, 100)
# 2. the forced left half for the empty right half
L = forced_left(0, 0, N); Lb = bytearray(N + 1); Lb[1:] = L
report("forced left half, empty right half", Lb, 100)
# 3. e for the empty right half, and where the 3-gaps are
row = 0; e = bytearray(N // 2)
for t in range(N):
    if t % 2 == 0: e[t // 2] = row & 1
    row = ((row << 1) | (t & 1)) ^ (row | (row >> 1))
report("e (column 1 at even times), empty right half", e + bytearray(N + 1 - len(e)), 300) if False else None
eb = bytearray(N + 1); eb[:len(e)] = e
sieve2 = sieve
bits = eb[:N // 2]
report("e (column 1 at even times), empty right half", bits, 300)
ones = [i for i in range(300, N // 2) if e[i]]
gaps = [b - a for a, b in zip(ones, ones[1:])]
three = bytearray(len(gaps) + 1)
for j, g in enumerate(gaps): three[j] = 1 if g == 3 else 0
report("which gaps are 3s (by gap number)", three[:len(gaps)], 2)
