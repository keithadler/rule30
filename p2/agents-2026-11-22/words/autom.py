# Sofic upper approximation A_k of the right-side language X_R.
# State: cells 1..k at an even time (bit i-1 = cell i). Two steps with column 0 = 0 then 1,
# cells k+1,k+2 at the even time free, and cell k+1 at the odd time derived (needs k+2, k+3?):
# two steps need cells up to k+2 at even time: after one step cells 1..k+1 known, after two 1..k.
import numpy as np, sys
def build(k):
    n=1<<k
    s=np.arange(n,dtype=np.int64)
    nxt=[]
    for inj in range(4):
        row=s | (inj<<k)            # k+2 cells
        # step with c=0 : new(i)=left ^ (x(i)|x(i+1)); cells 1..k+1
        left=(row<<1)               # bit i-1 -> left neighbour of cell i+... careful
        # cell i is bit i-1. left neighbour of cell i is bit i-2 => (row<<1) bit i-1; boundary c at bit0
        a=((row<<1)|0) ^ (row | (row>>1))
        a&=(1<<(k+1))-1
        b=((a<<1)|1) ^ (a | (a>>1))
        b&=(1<<k)-1
        nxt.append(b)
    return np.stack(nxt)   # 4 x n
def dfa(k,cap=200000):
    nxt=build(k); n=1<<k
    lab=(np.arange(n)&1).astype(bool)
    start=np.ones(n,dtype=bool)
    ids={start.tobytes():0}; sets=[start]; trans=[]
    i=0
    while i<len(sets):
        S=sets[i]; tr=[-1,-1]
        for a in (0,1):
            Sa=S & (lab if a else ~lab)
            if not Sa.any(): continue
            T=np.zeros(n,dtype=bool)
            idx=np.nonzero(Sa)[0]
            for j in range(4): T[nxt[j][idx]]=True
            key=T.tobytes()
            if key not in ids:
                ids[key]=len(sets); sets.append(T)
                if len(sets)>cap: return None,None
            tr[a]=ids[key]
        trans.append(tr); i+=1
    return trans,sets
if __name__=="__main__":
    for k in map(int,sys.argv[1:]):
        trans,sets=dfa(k)
        if trans is None: print(k,"cap"); continue
        N=len(trans)
        # word counts
        v=np.zeros(N,dtype=object); v[0]=1; cnt=[]
        for L in range(1,31):
            w=np.zeros(N,dtype=object)
            for i,(a,b) in enumerate(trans):
                if v[i]:
                    if a>=0: w[a]+=v[i]
                    if b>=0: w[b]+=v[i]
            v=w; cnt.append(int(v.sum()))
        # entropy
        M=np.zeros((N,N))
        for i,(a,b) in enumerate(trans):
            if a>=0: M[i,a]+=1
            if b>=0: M[i,b]+=1
        lam=max(abs(np.linalg.eigvals(M))) if N<3000 else -1
        print("k",k,"dfa states",N,"lambda %.5f"%lam); print(" counts",cnt)
