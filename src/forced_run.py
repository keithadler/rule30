import subprocess, sys, re
from concurrent.futures import ThreadPoolExecutor
def run(r, tr0, tr1, parts=24):
    n = 1 << r; step = (n + parts - 1) // parts
    def job(i):
        lo, hi = i * step, min(n, (i + 1) * step)
        if lo >= hi: return None
        out = subprocess.check_output(["./forced", "H", str(r), str(tr0), str(tr1), str(lo), str(hi)]).decode()
        m = re.search(r"best=(\d+) count=(\d+) exTr=(-?\d+) exR=(\d+)", out)
        return tuple(map(int, m.groups()))
    with ThreadPoolExecutor(10) as ex: res = [x for x in ex.map(job, range(parts)) if x]
    best = max(x[0] for x in res); cnt = sum(x[1] for x in res if x[0] == best)
    ex_ = [x for x in res if x[0] == best][0]
    return best, cnt, ex_[2], ex_[3]
if __name__ == "__main__":
    tr0, tr1 = int(sys.argv[1]), int(sys.argv[2])
    for r in range(int(sys.argv[3]), int(sys.argv[4]) + 1):
        b, c, t, R = run(r, tr0, tr1)
        print(f"r={r} best={b} count={c} example(tr={t},R={R}={bin(R)[2:].zfill(r)[::-1]})", flush=True)
