import sys, time
from mus import mus
p = int(sys.argv[1])
print("A   T    |MUS| cells per  maxPerT  maxCellT  secs")
for A in [2,3,4,5,6,8,10,12,14,16,20]:
    T = 3 * A + 8
    t = time.time(); m = mus(A, T, p)
    if m is None: print(A, T, "SAT"); continue
    per = [k[1] for k in m if k[0] == "per"]; cells = [k for k in m if k[0] == "cell"]
    print(f"{A:<3} {T:<4} {len(m):<5} {len(cells):<5} {len(per):<4} {max(per) if per else '-':<7} {max(k[1] for k in cells):<8} {time.time()-t:.0f}", flush=True)
