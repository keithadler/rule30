"""Lambda_n: all left rows (depth 1..n at time 0, phase 0) forced by no-11 words e. Local pattern census by depth."""
import sys, numpy as np
def no11(m):
    out=[0,1]
    for _ in range(m-1): out=[w<<1|b for w in out for b in (0,1) if not (b and w&1)]
    return out   # bit (m-1-s) = e(s)
def rows_from_e(m):
    """returns array (words, n) of left rows at time 0 to depth n=2m-? computed sideways. Vectorised over words."""
    ws=no11(m); W=len(ws); T=2*m
    e=np.array([[(w>>(m-1-s))&1 for s in range(m)] for w in ws],dtype=np.uint8)
    c0=np.tile(np.arange(T+1)&1,(W,1)).astype(np.uint8)       # column 0, times 0..T
    c1=np.ones((W,T),dtype=np.uint8); c1[:,0::2]=1-e          # column -1, times 0..T-1
    prev,cur=c0,c1; L=[]
    n=T-1
    for k in range(1,n+1):
        L.append(cur[:,0].copy())
        valid=cur.shape[1]-1
        nxt=cur[:,1:valid+1]^(cur[:,:valid]|prev[:,:valid])
        prev,cur=cur,nxt
    return e,np.array(L).T   # L[:,k-1] = cell at depth k; depends on e fully for k<=2m-1
if __name__=="__main__":
    m=int(sys.argv[1]); lmax=int(sys.argv[2])
    e,L=rows_from_e(m); n=L.shape[1]
    print("words",len(e),"depth",n, "distinct rows",len(np.unique(L,axis=0)))
    for l in range(1,lmax+1):
        miss=[]
        for a in range(1,n-l+2):
            code=np.zeros(len(L),dtype=np.int64)
            for j in range(l): code=code*2+L[:,a-1+j]
            miss.append((1<<l)-len(np.unique(code)))
        print(f"window length {l}: missing patterns by start depth:",' '.join(map(str,miss)))
