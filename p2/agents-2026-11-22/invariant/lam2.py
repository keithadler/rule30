import sys, numpy as np
from lam import rows_from_e
m=int(sys.argv[1]); e,L=rows_from_e(m); n=L.shape[1]
print("words",len(e),"depth",n)
last={}
for l in range(1,int(sys.argv[2])+1):
    for a in range(1,n-l+2):
        code=np.zeros(len(L),dtype=np.int64)
        for j in range(l): code=code*2+L[:,a-1+j]
        present=set(np.unique(code).tolist())
        miss=[format(v,f'0{l}b') for v in range(1<<l) if v not in present]
        if miss: last[l]=(a,miss)
        if miss and l<=4 and a>=7: print(f" l={l} depths {a}..{a+l-1}: missing {miss}")
    print(f"window {l}: deepest start depth with a missing pattern: {last.get(l,(0,))[0]}  (n={n})",flush=True)
