"""All right halves of width w whose forced left half has an eventually periodic tail (depth window [start,N], period <= maxp)."""
import subprocess, sys, collections
from concurrent.futures import ThreadPoolExecutor
def scan(tr, w, N=1500, start=750, maxp=700, parts=40):
    n = 1 << w; step = (n + parts - 1) // parts
    def job(i):
        lo, hi = i * step, min(n, (i + 1) * step)
        if lo >= hi: return []
        out = subprocess.check_output(["./forced_big", "T2", str(tr), str(w), str(N), str(start), str(maxp), str(lo), str(hi)]).decode().split()
        return [(int(out[j]), int(out[j + 1])) for j in range(0, len(out), 2)]
    with ThreadPoolExecutor(10) as ex: res = [x for part in ex.map(job, range(parts)) for x in part]
    return res
if __name__ == "__main__":
    w = int(sys.argv[1])
    for tr in (2, 3):
        res = scan(tr, w)
        h = collections.Counter(p for _, p in res)
        print(f"tr={tr} w={w}: {len(res)}/{1<<w} right halves with a tail of period<=700 (depth 750..1500); periods: {dict(sorted(h.items()))}", flush=True)
