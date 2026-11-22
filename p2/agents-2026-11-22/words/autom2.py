import numpy as np, sys, pickle, hashlib, zlib, time
from autom import build
from scc import minimize, sccs
def dfa(k):
    nxt=build(k); n=1<<k
    lab=(np.arange(n)&1).astype(bool)
    start=np.ones(n,dtype=bool)
    def key(T): return hashlib.blake2b(np.packbits(T).tobytes(),digest_size=16).digest()
    def comp(T): return zlib.compress(np.packbits(T).tobytes(),1)
    def dec(b): return np.unpackbits(np.frombuffer(zlib.decompress(b),dtype=np.uint8))[:n].astype(bool)
    ids={key(start):0}; store={0:comp(start)}; trans=[]; sizes=[n]
    i=0
    while i<len(sizes):
        S=dec(store.pop(i)); tr=[-1,-1]
        for a in (0,1):
            Sa=S & (lab if a else ~lab)
            idx=np.nonzero(Sa)[0]
            if len(idx)==0: continue
            T=np.zeros(n,dtype=bool)
            for j in range(4): T[nxt[j][idx]]=True
            kk=key(T)
            if kk not in ids:
                ids[kk]=len(sizes); store[len(sizes)]=comp(T); sizes.append(int(T.sum()))
            tr[a]=ids[kk]
        trans.append(tr); i+=1
        if i%2000==0: print(" ..",i,len(sizes),flush=True)
    return trans
if __name__=="__main__":
    k=int(sys.argv[1]); t0=time.time()
    trans=dfa(k)
    mt,s0=minimize(trans)
    pickle.dump((mt,s0),open(f"min{k}.pkl","wb"))
    N=len(mt)
    v=[0]*N; v[s0]=1; cnt=[]
    for L in range(1,61):
        w=[0]*N
        for i,(a,b) in enumerate(mt):
            if v[i]:
                if a>=0: w[a]+=v[i]
                if b>=0: w[b]+=v[i]
        v=w; cnt.append(sum(v))
    print("k",k,"dfa",len(trans),"min",N,"time %.0fs"%(time.time()-t0))
    print(" counts",cnt)
    comps=sccs(mt)
    for c in comps:
        cs=set(c)
        if len(c)==1 and c[0] not in mt[c[0]]: continue
        ix={v:i for i,v in enumerate(c)}
        M=np.zeros((len(c),len(c)))
        for v_ in c:
            for w_ in mt[v_]:
                if w_ in cs: M[ix[v_],ix[w_]]+=1
        lam=max(abs(np.linalg.eigvals(M))) if len(c)<6000 else -1
        desc=""
        if len(c)<=40:
            v_=c[0]; w=[]
            for _ in range(len(c)):
                for a in (0,1):
                    if mt[v_][a] in cs: w.append(str(a)); v_=mt[v_][a]; break
            desc="".join(w)
        print("  scc size",len(c),"lambda %.5f"%lam,desc,flush=True)
