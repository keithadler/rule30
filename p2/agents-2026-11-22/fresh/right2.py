import sys
def step(R,b): return ((R<<1)|b) ^ (R | (R>>1))
R=1<<5; T=4096
rows=[]
for t in range(T):
    rows.append(R); R=step(R,t&1)
# for each column k, smallest (P=2^j, tau) such that col k periodic with period P on [tau, T)
for k in range(1,60):
    col=[(rows[t]>>(k-1))&1 for t in range(T)]
    out=None
    for j in range(1,11):
        P=1<<j
        tau=T-P
        while tau>0 and col[tau-1]==col[tau-1+P]: tau-=1
        if tau < T-4*P and tau<T//2:
            out=(P,tau); break
    print(k,out, ''.join(map(str,col[out[1]:out[1]+min(out[0],64)])) if out else '')
