"""Twisted parity recurrences: sum_j sum_i zeta^i phi_j(window_k(F^j x) at i) = 0 in GF(2^r) for all finite rows x.
zeta = generator-power of given multiplicative order q in GF(2^r). Unknowns phi_j(v) in GF(2^r), phi_j(0)=0.
Trivial: twisted coboundaries psi(x1..x_{k-1}) - zeta*psi(x2..xk) [window index = leftmost cell], and pull-backs."""
import sys, numpy as np, itertools
from parity import step, codes, allrows, rank_null
POLY={1:0b11,2:0b111,3:0b1011,4:0b10011,6:0b1000011}
def gfmul(a,b,r):
    res=0
    while b:
        if b&1: res^=a
        a<<=1
        if a>>r&1: a^=POLY[r]
        b>>=1
    return res
def setup(q):
    r=next(r for r in (1,2,3,4,6) if ((1<<r)-1)%q==0)
    # find element of order q
    for g in range(2,1<<r) if r>1 else [1]:
        o=1; a=g
        while a!=1: a=gfmul(a,g,r); o+=1
        if o==q: return r,g
    return r,1
def mulmat(c,r):  # r x r binary matrix of multiplication by c: column b = bits of c*2^b
    M=np.zeros((r,r),dtype=np.int64)
    for b in range(r):
        v=gfmul(c,1<<b,r)
        for a in range(r): M[a,b]=(v>>a)&1
    return M
if __name__=="__main__":
    k=int(sys.argv[1]); m=int(sys.argv[2]); q=int(sys.argv[3]); n=int(sys.argv[4])
    r,z=setup(q); pw=[1]
    for i in range(q-1): pw.append(gfmul(pw[-1],z,r))
    X=allrows(n,k+2*m+2); Wd=X.shape[1]; K=(1<<k)-1
    zi=np.array([pw[i%q] for i in range(Wd)])
    MM=[mulmat(c,r) for c in range(1<<r)]
    # coefficient c_{j,v}(x) in GF(2^r): xor over positions; do per bit-plane of zeta^i
    coef=np.zeros((X.shape[0],(m+1)*K),dtype=np.int64)
    a=X
    for j in range(m+1):
        c=codes(a,k)
        for v in range(1,1<<k):
            hit=(c==v)
            val=np.zeros(X.shape[0],dtype=np.int64)
            for b in range(r):
                val|=((hit[:, ((zi>>b)&1)==1].sum(axis=1))&1)<<b
            coef[:,j*K+v-1]=val
        a=step(a)
    coef=np.unique(coef,axis=0)
    # expand to binary system: unknown bits (col*r+b), equations r per row
    A=np.zeros((coef.shape[0]*r,coef.shape[1]*r),dtype=np.int64)
    for cval in range(1,1<<r):
        rows_,cols_=np.nonzero(coef==cval)
        M=MM[cval]
        for a_ in range(r):
            for b in range(r):
                if M[a_,b]: A[rows_*r+a_,cols_*r+b]=1
    A=np.unique(A,axis=0)
    rk,_,_=rank_null(A,2); ker=A.shape[1]-rk
    # trivial vectors
    V=[]
    idx=np.arange(1<<k); hi=idx>>1; lo=idx&((1<<(k-1))-1)
    def put(vec,slot,fn):   # fn: GF values per pattern
        for v in range(1,1<<k):
            for b in range(r): vec[(slot*K+v-1)*r+b]^=(int(fn[v])>>b)&1
    for slot in range(m+1):
        for w in range(1,1<<(k-1)):
            for ab in range(r):
                a_=1<<ab
                # psi at window index i (cells i..i+k-2) minus same psi at index i+1: weight zeta^i * a vs zeta^{i+1}*a  -> as k-window density at i: a*[hi==w] + zeta^{-1}... 
                # sum_i z^i a psi(i) = sum_i z^(i+1) a psi(i+1); density at k-window i: a*[hi==w] + z*a*[lo==w]
                fn=np.where(hi==w,a_,0)^np.where(lo==w,gfmul(z,a_,r),0)
                vec=np.zeros(A.shape[1],dtype=np.int64); put(vec,slot,fn); V.append(vec)
    if k>=3:
        pats=np.array(list(itertools.product([0,1],repeat=k)),dtype=np.uint8)
        Fp=(pats[:,:-2]^(pats[:,1:-1]|pats[:,2:])); cF=np.zeros(1<<k,dtype=np.int64)
        for j in range(k-2): cF=cF*2+Fp[:,j]
        first=idx>>2
        for slot in range(m):
            for w in range(1,1<<(k-2)):
                for ab in range(r):
                    a_=1<<ab
                    # F(x) cells i..i+k-3 come from x cells i-1..i+k-2: k-window at index i-1 -> weight shift by zeta
                    fn0=np.where(cF==w,gfmul(z,a_,r),0); fn1=np.where(first==w,a_,0)
                    vec=np.zeros(A.shape[1],dtype=np.int64); put(vec,slot,fn0); put(vec,slot+1,fn1); V.append(vec)
    V=np.array(V); bad=int(((A@V.T)%2).any()); rt,_,_=rank_null(V,2)
    print(f"twist order q={q} (GF(2^{r})) k={k} m={m} n={n}: unknown bits {A.shape[1]} rank {rk} kernel {ker}; trivial span {rt} (in kernel: {not bad}); NONTRIVIAL {ker-rt}",flush=True)
