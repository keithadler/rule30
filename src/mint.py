import sys, time
from pysat.solvers import Cadical153
from sat_period import build
def unsat(A,T,p,t0):
    cl,_=build(A,T,p,t0); s=Cadical153(bootstrap_with=cl); r=s.solve(); s.delete(); return not r
t0mode=sys.argv[1]
for A in [4,8,16,32,64]:
    row=[]
    for p in [1,2,3,4,6,8,12]:
        t0 = 0 if t0mode=="0" else A
        lo=t0+p+1; hi=lo
        while not unsat(A,hi,p,t0):
            hi*=2
            if hi>600: break
        if hi>600: row.append((p,">600")); continue
        while lo<hi:
            m=(lo+hi)//2
            if unsat(A,m,p,t0): hi=m
            else: lo=m+1
        row.append((p,lo))
    print("A",A,"t0",t0mode,row,flush=True)
