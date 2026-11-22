"""Search for mod-p 'parity recurrences' of Rule 30 on finite rows:
   sum_j sum_i phi_j(window_k of F^j x at i) == 0 (mod p) for ALL finite rows x,
   phi_j : {0,1}^k -> Z_p, phi_j(0)=0.
Trivial solutions: coboundaries in each slot; pull-backs (psi on k-2 cells in slot j+1, -psi∘F in slot j).
Reports kernel dimension and dimension of the trivial span."""
import sys, numpy as np, itertools
def step(a):  # a: 2D uint8 rows, zero padded enough
    l=np.roll(a,1,axis=1); r=np.roll(a,-1,axis=1)
    return l ^ (a | r)
def codes(a,k):
    c=np.zeros(a.shape,dtype=np.int64)
    for j in range(k): c=c*2+np.roll(a,-j,axis=1)
    return c
def feats(X,k,m,p):
    out=[]; a=X
    for j in range(m+1):
        c=codes(a,k); 
        f=np.zeros((a.shape[0],1<<k),dtype=np.int64)
        for v in range(1,1<<k): f[:,v]=(c==v).sum(axis=1)
        out.append(f[:,1:]%p); a=step(a)
    return np.concatenate(out,axis=1)
def rank_null(M,p):
    M=M.copy()%p; rows,cols=M.shape; r=0; piv=[]
    for c in range(cols):
        nz=np.nonzero(M[r:,c])[0]
        if len(nz)==0: continue
        i=r+nz[0]; M[[r,i]]=M[[i,r]]
        M[r]=(M[r]*pow(int(M[r,c]),-1,p))%p
        mask=M[:,c]!=0; mask[r]=False
        M[mask]=(M[mask]-np.outer(M[mask,c],M[r]))%p
        piv.append(c); r+=1
        if r==rows: break
    return r,piv,M[:r]
def allrows(n,pad):
    N=1<<n
    X=np.zeros((N,n+2*pad),dtype=np.uint8)
    idx=np.arange(N)
    for b in range(n): X[:,pad+b]=(idx>>b)&1
    return X
def trivial(k,m,p):
    """generate trivial kernel vectors"""
    V=[]; K=(1<<k)-1
    def vec(slot,fn):  # fn: array len 2^k
        v=np.zeros((m+1)*K,dtype=np.int64); v[slot*K:(slot+1)*K]=fn[1:]%p; return v
    pats=np.array(list(itertools.product([0,1],repeat=k)),dtype=np.uint8)  # index = code (MSB first matches codes())
    for slot in range(m+1):
        for w in range(1,1<<(k-1)):
            # psi = indicator of (k-1)-pattern w ; coboundary psi(x1..xk-1)-psi(x2..xk)
            hi=np.arange(1<<k)>>1; lo=np.arange(1<<k)&((1<<(k-1))-1)
            fn=(hi==w).astype(np.int64)-(lo==w).astype(np.int64)
            V.append(vec(slot,fn))
    if k>=3:
        # pull-backs: psi = indicator of (k-2)-pattern w, psi∘F on k cells
        Fp=(pats[:,:-2]^(pats[:,1:-1]|pats[:,2:]))
        cF=np.zeros(1<<k,dtype=np.int64)
        for j in range(k-2): cF=cF*2+Fp[:,j]
        for slot in range(m):
            for w in range(1,1<<(k-2)):
                v=np.zeros((m+1)*K,dtype=np.int64)
                fn0=(cF==w).astype(np.int64)
                # psi in slot+1 placed as function of first k-2 cells
                first=np.arange(1<<k)>>2
                fn1=-(first==w).astype(np.int64)
                v[slot*K:(slot+1)*K]=fn0[1:]%p; v[(slot+1)*K:(slot+2)*K]=fn1[1:]%p
                V.append(v)
    return np.array(V)%p
if __name__=="__main__":
    k=int(sys.argv[1]); m=int(sys.argv[2]); p=int(sys.argv[3]); n=int(sys.argv[4])
    X=allrows(n,k+2*m+2)
    A=feats(X,k,m,p)
    A=np.unique(A,axis=0)
    r,piv,_=rank_null(A,p)
    ker=A.shape[1]-r
    T=trivial(k,m,p)
    # check trivial vectors are in kernel
    bad=int(((A@T.T)%p).any())
    rt,_,_=rank_null(T,p)
    print(f"k={k} m={m} p={p} n={n}: unknowns {A.shape[1]} rank {r} kernel {ker}; trivial span {rt} (in kernel: {not bad}); NONTRIVIAL {ker-rt}",flush=True)
