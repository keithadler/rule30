import sys, numpy as np
from repeatfit import evec
P1=(1<<31)-1; B1=1000003
def hashes(e):
    N=len(e); h=np.zeros(N+1,dtype=np.uint64); p=np.ones(N+1,dtype=np.uint64)
    hv=0; pv=1; H=[0]; Pw=[1]
    M=(1<<61)-1
    for v in e:
        hv=(hv*B1+v+1)%M; pv=(pv*B1)%M; H.append(hv); Pw.append(pv)
    return H,Pw,M
def lpf_ge(e,H,Pw,M,l):
    # boolean array over i2: does e[i2:i2+l] occur starting earlier?
    N=len(e); first={}; out=[]
    for i in range(N-l+1):
        g=(H[i+l]-H[i]*Pw[l])%M
        if g in first: out.append(i)
        else: first[g]=i
    return out   # sorted list of i2 with LPF>=l
if __name__=="__main__":
    N=int(sys.argv[1])
    for R in [0,1,5,0b110101,12345]:
        e=evec(R,N); H,Pw,M=hashes(e)
        # f(l)=min i2 with LPF(i2)>=l ; nondecreasing in l. need = max_l 2l-2f(l)+1
        best=-10**9; arg=None; l=1
        while l<N:
            lst=lpf_ge(e,H,Pw,M,l)
            if not lst: break
            f=lst[0]
            # skip ahead: actual LPF at f
            ll=l
            # extend l maximal with same f by direct LCE against first occurrence
            v=2*l-2*f+1
            if v>best: best=v; arg=(f,l)
            l+=1 if l<400 else max(1,l//200)
        # late repeats
        def late(cut):
            lo,hi=1,N
            while lo<hi:
                mid=(lo+hi+1)//2
                lst=lpf_ge(e,H,Pw,M,mid)
                if lst and lst[-1]>=cut and any(i>=cut for i in lst) and (len(e)-mid)>=cut: lo=mid
                else: hi=mid-1
            return lo
        gaps=[]; last=None
        for i,v in enumerate(e):
            if v:
                if last is not None: gaps.append(i-last)
                last=i
        from collections import Counter
        print("R=%d N=%d least w (grid)=%d at (i2,l)=%s; longest earlier-occurring factor starting after N/2: %d; after 9N/10: %d; gaps 2nd half %s"%(R,N,best,arg,late(N//2),late(9*N//10),dict(Counter(gaps[len(gaps)//2:]))),flush=True)
