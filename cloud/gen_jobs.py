import random, tarfile, io, os, sys
random.seed(30)
jobs = []
for w in range(27, 32):                                   # tails, both period-2 traces
    chunk = 1 << 21
    for tr in (2, 3):
        for lo in range(0, 1 << w, chunk): jobs.append(f"T {w} {tr} {lo} {min(1 << w, lo + chunk)}")
for r in range(33, 38):                                   # horizons
    chunk = 1 << 27
    for tr in (2, 3):
        for lo in range(0, 1 << r, chunk): jobs.append(f"H {r} {tr} {lo} {min(1 << r, lo + chunk)}")
order = ["T 27","T 28","H 33","T 29","H 34","T 30","H 35","T 31","H 36","H 37"]   # cheap and most informative first, so a time cut loses only the tail end
def rank(j):
    k = " ".join(j.split()[:2]); return order.index(k)
random.shuffle(jobs); jobs.sort(key=rank)
NC = int(sys.argv[1])
pods = [jobs[i::NC] for i in range(NC)]
sat = [f"RS 84 6 {tr} {w} 20 700" for tr in (2, 3) for w in (22, 24, 28)] + [f"ES {P} 40" for P in range(201, 321)]
os.makedirs("bundles", exist_ok=True)
def bundle(name, lines, par=None):
    with tarfile.open(f"bundles/{name}.tgz", "w:gz") as t:
        for f in ("forced64.c", "ether_sat.py", "reach2.py", "boot.sh", "runjob.sh"): t.add(f)
        data = ("\n".join(lines) + "\n").encode(); ti = tarfile.TarInfo("jobs.txt"); ti.size = len(data); t.addfile(ti, io.BytesIO(data))
        if par: d = str(par).encode(); ti = tarfile.TarInfo("PAR"); ti.size = len(d); t.addfile(ti, io.BytesIO(d))
    return os.path.getsize(f"bundles/{name}.tgz")
for i, p in enumerate(pods): print(f"r30-c{i+1}: {len(p)} jobs, bundle {bundle(f'r30-c{i+1}', p)} bytes")
print(f"r30-sat: {len(sat)} jobs, bundle {bundle('r30-sat', sat, par=8)} bytes"); print("total jobs", len(jobs), "+", len(sat))
