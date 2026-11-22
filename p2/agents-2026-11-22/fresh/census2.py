import sys, collections
from wall import reach
from trap2 import trap
def step(R,b): return ((R<<1)|b) ^ (R | (R>>1))
_,K=trap(20,4096)
_,K2=trap(20,4096,1<<5)
R=sum(1<<i for i,c in enumerate('11011001') if c=='1')
for t in range(8192): R=step(R,t&1)
K25=reach(R&((1<<34)-1),34,0)
print(len(K),len(K2),len(K25))
m20=(1<<20)-1; m34=(1<<34)-1
W=int(sys.argv[1]); T=int(sys.argv[2])
res=collections.Counter(); late=collections.Counter(); others=[]
for R0 in range(1<<W):
    R=R0; hit=None
    for t in range(T):
        p=t&1
        if (p,R&m20) in K: hit='gaps35'; break
        if (p,R&m20) in K2: hit='wall2'; break
        if (p,R&m34) in K25: hit='wall25'; break
        R=step(R,p)
    if hit: res[hit]+=1; late[hit]=max(late[hit],t)
    else: res['none']+=1; others.append(R0)
print(dict(res),'latest entry',dict(late))
print('not captured:',[bin(x)[2:][::-1] for x in others[:30]])
