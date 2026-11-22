"""Affine GF(2) relations among cells in a spacetime window beside an alternating centre column.
Configurations: random right half (width RW) + forced left half (megacheck.forced_left), phase 0.
Sample: cells (col, dt) for col in [-K..K], dt in 0..H-1, at every even time t in [T0,T1)."""
import sys, random, numpy as np
sys.path.insert(0,'/Users/keith/Documents/GitHub/rule30/p2')
from megacheck import forced_left
def spacetime(R, RW, N, T):
    L=forced_left(R,0,N)
    W=2*N+1; row=np.zeros(W,dtype=np.uint8)
    for k in range(1,N+1): row[N-k]=L[k-1]
    for i in range(1,RW+1): row[N+i]=(R>>(i-1))&1
    out=np.zeros((T,W),dtype=np.uint8)
    for t in range(T):
        out[t]=row
        l=np.concatenate(([0],row[:-1])); r=np.concatenate((row[1:],[0]))
        row=l^(row|r)
    return out
def gf2_kernel(A):
    """A: samples x vars (uint8). returns basis of {v: A v = 0} via RREF of A; pivots are leftmost vars"""
    A=np.unique(A,axis=0).copy(); rows,cols=A.shape; r=0; piv=[]
    for c in range(cols):
        nz=np.nonzero(A[r:,c])[0]
        if len(nz)==0: continue
        i=r+nz[0]; A[[r,i]]=A[[i,r]]
        m=A[:,c].astype(bool); m[r]=False; A[m]^=A[r]
        piv.append(c); r+=1
        if r==rows: break
    free=[c for c in range(cols) if c not in piv]
    basis=[]
    for f in free:
        v=np.zeros(cols,dtype=np.uint8); v[f]=1
        for j,pc in enumerate(piv): v[pc]=A[j,f]
        basis.append(v)
    return basis
if __name__=="__main__":
    K=int(sys.argv[1]); H=int(sys.argv[2]); T0=int(sys.argv[3]); T1=int(sys.argv[4]); M=int(sys.argv[5]); RW=int(sys.argv[6])
    random.seed(1); N=T1+H+K+5
    # variable order: near cells FIRST (pivots), so each basis vector = one far 'free' cell expressed via nearer cells
    names=[(c,dt) for c in sorted(range(-K,K+1),key=lambda c:(abs(c),c)) for dt in range(H)]
    S=[]
    for _ in range(M):
        R=random.getrandbits(RW)
        st=spacetime(R,RW,N,T1+H)
        assert all(st[t,N]==(t&1) for t in range(T1+H)), "centre not alternating"
        for t in range(T0,T1,2):
            S.append([1]+[st[t+dt,N+c] for (c,dt) in names])
    A=np.array(S,dtype=np.uint8)
    B=gf2_kernel(A)
    print(f"K={K} H={H} t in [{T0},{T1}) configs={M} RW={RW}: samples {len(S)}, vars {A.shape[1]}, affine relations {len(B)}")
    far=0
    for v in B:
        terms=[("1" if i==0 else f"x({names[i-1][0]},{names[i-1][1]})") for i in np.nonzero(v)[0]]
        cols_=[names[i-1][0] for i in np.nonzero(v)[0] if i>0]
        mx=max(abs(c) for c in cols_)
        tag="" if (min(cols_)>=-6 and max(cols_)<=5) else "   <-- reaches beyond [-6,5]"
        far+= tag!=""
        print("  "+" + ".join(terms)+" = 0"+tag)
    print("relations reaching beyond columns [-6,5]:",far)
