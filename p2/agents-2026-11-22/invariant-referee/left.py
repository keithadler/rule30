# independent: forced left rows from e (phase 0), bit-parallel over all no-11 words
import sys, numpy as np, random
def no11(m):
    ws=[[]]
    for _ in range(m):
        ws=[w+[b] for w in ws for b in (0,1) if not (b and w and w[-1])]
    return np.array(ws,dtype=np.uint8)
def forced(E):
    # E: (N,m) e(0..m-1). times 0..2m-1 known for col0, col1 known at even times (odd irrelevant)
    N,m=E.shape; T=2*m
    c0=np.tile((np.arange(T+1)%2).astype(np.uint8),(N,1))  # col 0 times 0..T
    # col -1 times 0..T-1
    y=np.zeros((N,T),dtype=np.uint8); y[:,0::2]=E; y[:,1::2]=1  # at odd times OR is 1 anyway
    cm1=c0[:,1:T+1]^(c0[:,:T]|y)
    cols=[c0,cm1]  # cols[d] = column -d, length T+1-d
    while cols[-1].shape[1]>1:
        a=cols[-1]; b=cols[-2]; L=a.shape[1]-1
        cols.append(a[:,1:L+1]^(a[:,:L]|b[:,:L]))
    return cols
if __name__=="__main__":
    m=int(sys.argv[1]); E=no11(m); cols=forced(E); print("words",len(E),"maxdepth",len(cols)-1)
    # claim 4, at every even time available
    ok7=True;ok12=True;ok010=True;ok13=True
    for s in range(0,m):
        t=2*s
        if s+3<m and cols[7].shape[1]>t: ok7&=bool((cols[7][:,t]==(1^E[:,s+2]^E[:,s+3])).all())
        if cols[14].shape[1]>t:
            # only words whose prefix-validity matters: all rows valid
            a=cols[12][:,t]; ok12&=bool((cols[14][:,t][a==1]==1).all()); ok13&=bool((cols[13][:,t][a==1]==1).all())
            ok010&=not bool(((cols[11][:,t]==0)&(a==1)&(cols[13][:,t]==0)).any())
    print("col-7 even:",ok7,"x12=>x14:",ok12,"x12=>x13:",ok13,"no 010 at 11-13:",ok010)
    # census at time 0
    D=len(cols)-1; row=np.stack([cols[d][:,0] for d in range(1,D+1)],axis=1)
    for l in range(1,int(sys.argv[2])+1):
        last=0; lastfull=None
        for a in range(1,D-l+2):
            code=np.zeros(len(row),dtype=np.int64)
            for j in range(l): code=code*2+row[:,a-1+j]
            if len(np.unique(code))<(1<<l): last=a
        print("l",l,"deepest start with missing pattern",last,"(max start",D-l+1,")",flush=True)
