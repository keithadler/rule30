import sys, random
from wall import reach
from trap2 import trap
def step(R,b): return ((R<<1)|b) ^ (R | (R>>1))
m=20
_,K=trap(m,4096)            # 3/5 trap (from empty right half)
_,K2=trap(m,4096,1<<5)      # gap-2 wall (single one at cell 6)
print(len(K),len(K2),len(K&K2))
mask=(1<<m)-1
W=int(sys.argv[1]); T=int(sys.argv[2])
res={'K':0,'K2':0,'none':0}; tmax=0; others=[]
import collections
times=collections.Counter()
for R0 in range(1<<W):
    R=R0; hit=None
    for t in range(T):
        s=(t&1,R&mask)
        if s in K: hit=('K',t); break
        if s in K2: hit=('K2',t); break
        R=step(R,t&1)
    if hit: res[hit[0]]+=1; tmax=max(tmax,hit[1])
    else: res['none']+=1; others.append(R0)
print(res,'latest entry time',tmax)
print('not captured:',[bin(x)[2:][::-1] for x in others[:20]])
