import sys
from wall import reach
def step(R,b): return ((R<<1)|b) ^ (R | (R>>1))
R=1<<5
t0=int(sys.argv[2]); m=int(sys.argv[1])
for t in range(t0): R=step(R,t&1)
start=R&((1<<m)-1)
print('start',''.join(str((start>>k)&1) for k in range(m)))
S=reach(start,m,t0&1)
print('reachable',len(S))
for k in range(1,m+1):
    print(k,len({(p,R&((1<<k)-1)) for p,R in S}),end='; ')
