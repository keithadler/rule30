import subprocess, collections, time, sys
from concurrent.futures import ThreadPoolExecutor
def scan(tr, w, N=3000, start=1000, maxp=1500, parts=96):
    n = 1 << w; step = max(64, ((n + parts - 1) // parts + 63) // 64 * 64)
    def job(lo):
        out = subprocess.check_output(["./forced64_big", "T", str(w), str(tr), str(N), str(start), str(maxp), str(lo), str(min(n, lo + step))]).decode().split()
        return [(int(out[j]), int(out[j + 1])) for j in range(0, len(out), 2)]
    with ThreadPoolExecutor(10) as ex: return [x for part in ex.map(job, range(0, n, step)) for x in part]
if __name__ == "__main__":
    for w in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        for tr in (2, 3):
            t = time.time(); res = scan(tr, w); h = collections.Counter(p for _, p in res)
            rare = {p: [R for R, q in res if q == p][:3] for p in h if p not in (7, 14, 28, 728)}
            print(f"w={w} tr={tr}: {len(res)} tails ({100*len(res)/(1<<w):.2f}%); periods {dict(sorted(h.items()))}; examples of rare periods {rare}  ({time.time()-t:.0f}s)", flush=True)
