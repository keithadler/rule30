import subprocess, sys
def F(x):
    n = len(x); return [x[(i - 1) % n] ^ (x[i] | x[(i + 1) % n]) for i in range(n)]
def check(bits, D):
    x = [int(c) for c in bits[::-1]]              # reverse: string runs leftwards, ring state in position order
    P = len(x); y = F(F(x))
    ok = all(y[i] == x[(i - D) % P] for i in range(P))
    seen = [tuple(x)]; z = x
    for _ in range(100000):
        z = F(z)
        if tuple(z) == seen[0]: break
        seen.append(tuple(z))
    else: return ok, None, None
    m = len(seen); alt = [k for k in range(P) if m % 2 == 0 and all(seen[t][k] != seen[(t + 1) % m][k] for t in range(m))]
    mp = min(d for d in range(1, P + 1) if P % d == 0 and all(x[i] == x[(i + d) % P] for i in range(P)))
    return ok, m, (len(alt), mp)
for D in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
    out = subprocess.run(["./nlfsr2", str(D), "20000"], capture_output=True, text=True)
    ncyc = out.stderr.strip().split(": ")[1]; hits = []; bad = 0
    for l in out.stdout.splitlines():
        p = l.split()
        if len(p) < 4: continue            # cycle too long to print
        ok, m, info = check(p[3], D)
        if not ok: bad += 1
        if info and info[0] > 0: hits.append((int(p[2][2:]), m, info))
    print(f"D={D}: {ncyc}; self-check failures {bad}; alternating-site backgrounds (P, cycle, (alt sites, min period)): {hits}", flush=True)
