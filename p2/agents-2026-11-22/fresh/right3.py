import sys
def step(R,b): return ((R<<1)|b) ^ (R | (R>>1))
R=1<<5; T=1<<16
K=40
cols=[[] for _ in range(K+1)]
for t in range(T):
    for k in range(1,K+1): cols[k].append((R>>(k-1))&1)
    R=step(R,t&1) & ((1<<3000)-1) if False else step(R,t&1)
    if t%4096==0: R=R  # no truncation
for k in range(1,K+1):
    col=cols[k]; out=None
    for j in range(1,14):
        P=1<<j
        tau=T-P
        while tau>0 and col[tau-1]==col[tau-1+P]: tau-=1
        if tau < T-4*P:
            out=(P,tau); break
    print(k,out)
