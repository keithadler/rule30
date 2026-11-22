# Sparse follower automaton of A_k after a word u. Start set: all prefixes, handled by reading u
# from a dense start at k0<=k cells?  Trick: the first len(u) double steps from "all rows" are done densely on
# k+2*len(u) ... too big; instead start dense at k and read u (exact definition of A_k).
import numpy as np, sys, hashlib, pickle, time
from scc import minimize, sccs
k=int(sys.argv[1]); u=sys.argv[2]
def nxt(idx,inj):
    row=idx | (np.int64(inj)<<np.int64(k))
    a=((row<<1)) ^ (row | (row>>1)); a&=(1<<(k+1))-1
    b=((a<<1)|1) ^ (a | (a>>1)); b&=(1<<k)-1
    return b
def step(idx,a):
    idx=idx[(idx&1)==a]
    if len(idx)==0: return None
    return np.unique(np.concatenate([nxt(idx,j) for j in range(4)]))
t0=time.time()
# dense start in chunks: all 2^k states with first cell = u[0]
S=None
CH=1<<22
parts=[]
for lo in range(0,1<<k,CH):
    idx=np.arange(lo,min(lo+CH,1<<k),dtype=np.int64)
    T=step(idx,int(u[0]))
    if T is not None: parts.append(T)
    if len(parts)>=8: parts=[np.unique(np.concatenate(parts))]
S=np.unique(np.concatenate(parts)); del parts
for ch in u[1:]:
    S=step(S,int(ch))
print("k",k,"set size after u:",len(S),"%.0fs"%(time.time()-t0),flush=True)
def key(T): return hashlib.blake2b(T.tobytes(),digest_size=16).digest()
ids={key(S):0}; store={0:S}; trans=[]; cnt=1; i=0; mx=len(S)
while i<cnt:
    S=store.pop(i); row=[-1,-1]
    for a in (0,1):
        T=step(S,a)
        if T is None: continue
        kk=key(T)
        if kk not in ids: ids[kk]=cnt; store[cnt]=T; cnt+=1; mx=max(mx,len(T))
        row[a]=ids[kk]
    trans.append(row); i+=1
    if i%200==0: print(" ..",i,cnt,"%.0fs"%(time.time()-t0),flush=True)
mt,s=minimize(trans)
pickle.dump((mt,s),open(f"fol{k}.pkl","wb"))
comps=[c for c in sccs(mt) if len(c)>1 or c[0] in mt[c[0]]]
import numpy.linalg as la
def lam(c):
    cs=set(c); ix={v:i for i,v in enumerate(c)}; M=np.zeros((len(c),len(c)))
    for v in c:
        for w in mt[v]:
            if w in cs: M[ix[v],ix[w]]+=1
    return max(abs(la.eigvals(M)))
print("k",k,"follower dfa",len(trans),"min",len(mt),"max set",mx,"sccs",[(len(c),round(float(lam(c)),5)) for c in comps],"%.0fs"%(time.time()-t0))
c=max(comps,key=len); cs=set(c)
def readable(w):
    S=cs
    for ch in w:
        S={mt[v][int(ch)] for v in S if mt[v][int(ch)] in cs}
        if not S: return False
    return True
forb=[]; cur=[""]
for L in range(1,70):
    nx=[]
    for w in cur:
        for a in "01":
            x=w+a
            if readable(x): nx.append(x)
            elif readable(x[1:]): forb.append(x)
    cur=nx
    if len(cur)>200000: break
def gaps(w):
    return "-".join(str(len(x)+1) for x in w.split("1")[1:-1]) if w.count("1")>=2 else w
print(" minimal forbidden factors:",[(f if f.count('1')<3 else "gaps "+gaps(f)) for f in forb])
