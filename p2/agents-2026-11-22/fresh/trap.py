import sys
from wall import reach
def step(R,b): return ((R<<1)|b) ^ (R | (R>>1))
R0=int(sys.argv[3],2) if len(sys.argv)>3 else 0
t0=int(sys.argv[2]); m=int(sys.argv[1])
R=R0
for t in range(t0): R=step(R,t&1)
start=R&((1<<m)-1)
print('start',''.join(str((start>>k)&1) for k in range(m)))
S=reach(start,m,t0&1)
print('reachable',len(S),'of',2<<m)
print([len({(p,R&((1<<k)-1)) for p,R in S}) for k in range(1,m+1)])
# e-language: graph on even-phase states, label = col1 ; count words of length n
from collections import defaultdict
def stp(R,b,inp,m):
    full = R | (inp<<m)
    return (((R<<1)|b) ^ (R | (full>>1))) & ((1<<m)-1)
ev=[R for p,R in S if p==0]
succ={}
for R in ev:
    s=set()
    for a in (0,1):
        R1=stp(R,0,a,m)
        for b in (0,1): s.add(stp(R1,1,b,m))
    succ[R]=s
# count distinct e-words of length n via subset construction
cur={frozenset(ev)}
cnt=[]
for n in range(1,31):
    nxt=set()
    for A in cur:
        for bit in (0,1):
            B=frozenset(x for R in A if (R&1)==bit for x in succ[R])
            if B: nxt.add(B)
    cur=nxt; cnt.append(len(cur))
print('distinct subset-states by length (upper bd on words):',cnt)
