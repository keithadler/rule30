import sys, time
from pysat.solvers import Cadical153
from sat_period import build
from mus import mus
def unsat(A,T,p):
    cl,_=build(A,T,p,0,prune=True); s=Cadical153(bootstrap_with=cl); r=s.solve(); s.delete(); return not r
p=int(sys.argv[1])
print("A   Tmin  |MUS| cells per  maxPerT  area(cone to Tmin)")
for A in [2,3,4,5,6,8,10,12,14,16,20,24]:
    lo=A+1
    while not unsat(A,lo,p): lo+=1
    m=mus(A,lo,p); per=[k[1] for k in m if k[0]=="per"]; cells=[k for k in m if k[0]=="cell"]
    print(f"{A:<3} {lo:<5} {len(m):<5} {len(cells):<5} {len(per):<4} {max(per):<7}", flush=True)
