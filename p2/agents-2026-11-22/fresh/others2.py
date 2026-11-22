import sys
from wall import reach
def step(R,b): return ((R<<1)|b) ^ (R | (R>>1))
w='11011001'
R=sum(1<<i for i,c in enumerate(w) if c=='1')
rows=[]
for t in range(8192+28):
    rows.append(R); R=step(R,t&1)
R=rows[8192]
print(''.join(str((R>>k)&1) for k in range(70)))
# periodic strip width: columns with period 14 over last stretch
T=8192
for k in range(1,60):
    col=[(rows[t]>>(k-1))&1 for t in range(T-2000,T)]
    per=all(col[i]==col[i+14] for i in range(len(col)-14))
    if not per: print('first non-period-14 column:',k); break
for m in map(int,sys.argv[1:]):
    S=reach(R&((1<<m)-1),m,0)
    print(m,len(S),[len({(p,x&((1<<k)-1)) for p,x in S}) for k in (1,2,4,8,12,16)],flush=True)
