import sys,time; sys.path.insert(0,sys.argv[1])
from ref import *
k=int(sys.argv[2]); nmax=int(sys.argv[3])
exact=[2,3,5,8,12,17,25,36,50,68,91,119,156,199,251,316,393,487,596,721,875,1054,1255,1493,1780,2111,2483,2904,3378,3908]
level={}; S=np.arange(1<<k,dtype=np.uint64); level[S.tobytes()]=(S,1); t0=time.time()
S18=None
for n in range(1,nmax+1):
    nxt={}; cnt=0
    for key,(S,m) in level.items():
        for a in (0,1):
            F=S[(S&np.uint64(1))==np.uint64(a)]
            if len(F)==0: continue
            cnt+=m
            T=step2(F,k); kb=T.tobytes()
            if kb in nxt: nxt[kb]=(T,nxt[kb][1]+m)
            else: nxt[kb]=(T,m)
    level=nxt
    print(n,cnt,exact[n-1] if n<=30 else '', "OK" if n<=30 and cnt==exact[n-1] else "DIFF", len(level), round(time.time()-t0),flush=True)
