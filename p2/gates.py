"""Rule 30 as 'slide right, flip unless the two cells ahead are empty'.
  x_{t+1}(i) = not x_t(i-1)   unless x_t(i) = x_t(i+1) = 0 (a 'gate'), where x_{t+1}(i) = x_t(i-1).
Flip every other row (z = x xor (t mod 2)): bits slide right unchanged and flip exactly at gates;
the alternating column 0,1,0,1,... becomes a column of zeros.
Checks: (1) the gate form of the rule; (2) parity of ones in row t+1 = parity of the number of blocks
of ones in row t; (3) each cell equals the starting cell on its diagonal xor the parity of gates crossed."""
import random
from megacheck import forced_left
random.seed(4)
def step(cur): return {i for i in range(min(cur) - 1, max(cur) + 2) if ((i - 1) in cur) != ((i in cur) or ((i + 1) in cur))}
ok1 = ok2 = ok3 = True
for trial in range(30):
    cur = {i for i in range(-10, 11) if random.random() < 0.5} | {0}
    rows = [cur]
    for t in range(60): rows.append(step(rows[-1]))
    for t in range(60):
        x, n = rows[t], rows[t + 1]
        for i in range(-80, 81):
            gate = (i not in x) and ((i + 1) not in x)
            if ((i in n) != (((i - 1) in x) != (not gate))): ok1 = False
        ones = sorted(x); runs = sum(1 for j in ones if (j - 1) not in x)
        if len(n) % 2 != runs % 2: ok2 = False
    for i in range(-5, 6):                 # cell (60, i): follow its diagonal back to time 0
        g = 0
        for t in range(60):
            p = i - 60 + t + 1              # position the bit moves INTO at time t+1 is p; gate tested at (t, p)
            if (p not in rows[t]) and ((p + 1) not in rows[t]): g += 1
        start = (i - 60) in rows[0]
        if (i in rows[60]) != (start != ((60 - g) % 2 == 1)): ok3 = False
print("gate form of the rule:", ok1)
print("parity of ones in the next row = parity of the number of blocks of ones:", ok2)
print("cell = start of its diagonal, flipped once per non-gate step:", ok3)
# the alternating column: count gates met INSIDE the pattern by each incoming diagonal
N = 400
R = random.getrandbits(30) | 1
L = forced_left(R, 0, N)
cur = {-(k + 1) for k in range(N) if L[k]} | {j + 1 for j in range(30) if (R >> j) & 1}
rows = [cur]
for t in range(N - 60): rows.append(step(rows[-1]))
par = []
for k in range(1, 300):
    g = 0
    for t in range(k):
        p = -k + t + 1
        if (p not in rows[t]) and ((p + 1) not in rows[t]): g += 1
    par.append(((k - g) % 2) ^ (1 if -k in rows[0] else 0))
print("alternating column: value arriving at the center on diagonal k equals k mod 2 for k = 1..299:", all(par[k - 1] == k % 2 for k in range(1, 300)))
