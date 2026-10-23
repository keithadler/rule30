"""For each periodic tail (period-2 traces), where does it land? Ring of the tail's spatial period P -> transient, cycle length m, minimal spatial period q of the cycle states.
Question: are (q, m) a function of P alone?"""
import subprocess, collections, sys
from concurrent.futures import ThreadPoolExecutor
from tails_scan import scan
def orbit_cycle(state):
    P = len(state); seen = {}; order = []; s = tuple(state)
    while s not in seen:
        seen[s] = len(order); order.append(s); s = tuple(s[(k + 1) % P] ^ (s[k] | s[(k - 1) % P]) for k in range(P))
    j = seen[s]; return j, order[j:]
def minper(x):
    P = len(x); return min(d for d in range(1, P + 1) if P % d == 0 and all(x[i] == x[(i + d) % P] for i in range(P)))
def landing(args):
    tr, w, R, P = args
    L = subprocess.check_output(["./forced_big", "L", str(tr), str(w), str(R), "1700"]).decode().strip()
    st = [int(c) for c in L[1000:1000 + P]]; trans, cyc = orbit_cycle(st)
    return P, len(cyc), min(minper(c) for c in cyc), trans
if __name__ == "__main__":
    tab = collections.defaultdict(collections.Counter); tr_range = collections.defaultdict(lambda: [10**9, 0])
    for w in map(int, sys.argv[1:]):
        for tr in (2, 3):
            rows = scan(tr, w)
            with ThreadPoolExecutor(10) as ex: out = list(ex.map(landing, [(tr, w, R, P) for R, P in rows]))
            for P, m, q, t in out:
                tab[P][(q, m)] += 1; r = tr_range[P]; r[0] = min(r[0], t); r[1] = max(r[1], t)
            print(f"w={w} tr={tr}: {len(out)} tails", flush=True)
    print("tail period P -> landing (min spatial period q, cycle length m): count; transient range")
    for P in sorted(tab): print(f"  P={P:<4} -> {dict(tab[P])}   transient {tr_range[P][0]}..{tr_range[P][1]}")
