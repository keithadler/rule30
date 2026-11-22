# Follower automaton of A_k after reading a word u from the full start set.
import numpy as np, sys, hashlib, zlib, pickle, time
from scc import minimize, sccs
k=int(sys.argv[1]); u=sys.argv[2]
n=1<<k
def nxt(idx,inj):
    row=idx | (inj<<k)
    a=((row<<1)) ^ (row | (row>>1)); a&=(1<<(k+1))-1
    b=((a<<1)|1) ^ (a | (a>>1)); b&=(1<<k)-1
    return b
def step(S,a):
    idx=np.nonzero(S)[0]
    idx=idx[(idx&1)==a]
    if len(idx)==0: return None
    T=np.zeros(n,dtype=bool)
    for j in range(4): T[nxt(idx,j)]=True
    return T
t0=time.time()
S=np.ones(n,dtype=bool)
for ch in u: S=step(S,int(ch))
def key(T): return hashlib.blake2b(np.packbits(T).tobytes(),digest_size=16).digest()
def comp(T): return zlib.compress(np.packbits(T).tobytes(),1)
def dec(b): return np.unpackbits(np.frombuffer(zlib.decompress(b),dtype=np.uint8))[:n].astype(bool)
ids={key(S):0}; store={0:comp(S)}; trans=[]; cnt=1; i=0
while i<cnt:
    S=dec(store.pop(i)); row=[-1,-1]
    for a in (0,1):
        T=step(S,a)
        if T is None: continue
        kk=key(T)
        if kk not in ids: ids[kk]=cnt; store[cnt]=comp(T); cnt+=1
        row[a]=ids[kk]
    trans.append(row); i+=1
    if i%50==0: print(" ..",i,cnt,"%.0fs"%(time.time()-t0),flush=True)
mt,s=minimize(trans)
pickle.dump((mt,s),open(f"fol{k}.pkl","wb"))
comps=[c for c in sccs(mt) if len(c)>1 or c[0] in mt[c[0]]]
print("k",k,"follower dfa",len(trans),"min",len(mt),"nontrivial sccs",[len(c) for c in comps],"%.0fs"%(time.time()-t0))
# minimal forbidden factors of the follower language's recurrent part (largest scc)
c=max(comps,key=len); cs=set(c)
def readable(w):
    S=cs
    for ch in w:
        S={mt[v][int(ch)] for v in S if mt[v][int(ch)] in cs}
        if not S: return False
    return True
forb=[]; cur=[""]
for L in range(1,60):
    nx=[]
    for w in cur:
        for a in "01":
            x=w+a
            if readable(x): nx.append(x)
            elif readable(x[1:]): forb.append(x)
    cur=nx
print(" minimal forbidden factors (len<60):",forb)
