"""First UNSAT horizon T(A,p) for column 0 periodic with period p from t=0 (pruned encoding). Prints T-A."""
import sys
from pysat.solvers import Cadical153
from sat_period import build
def unsat(A,T,p):
    cl,_=build(A,T,p,0,prune=True); s=Cadical153(bootstrap_with=cl); r=s.solve(); s.delete(); return not r
As=list(range(2,25,2)); Ps=list(range(1,17))
print("T-A table; rows A, cols p=1..16"); print("A\\p "+" ".join(f"{p:3}" for p in Ps))
for A in As:
    row=[]
    for p in Ps:
        lo=max(A,p)+1; hi=lo
        while not unsat(A,hi,p): lo=hi+1; hi*=2
        while lo<hi:
            m=(lo+hi)//2
            if unsat(A,m,p): hi=m
            else: lo=m+1
        row.append(lo-A)
    print(f"{A:<4}"+" ".join(f"{v:3}" for v in row), flush=True)
