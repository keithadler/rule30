import sys,time,hashlib; sys.path.insert(0,sys.argv[1])
from ref import *
k=int(sys.argv[2]); t0=time.time()
S=np.arange(1<<k,dtype=np.uint64)
h=lambda S: hashlib.blake2b(S.tobytes(),digest_size=16).digest()
ids={h(S):0}; stack=[(0,S)]; edges=[]
while stack:
    i,S=stack.pop()
    for a in (0,1):
        T=read(S,a,k)
        if len(T)==0: continue
        key=h(T)
        if key not in ids:
            ids[key]=len(ids); stack.append((ids[key],T))
            if len(ids)%20000==0: print(len(ids),len(stack),round(time.time()-t0),flush=True)
        edges.append((i,ids[key],a))
n=len(ids); print("k",k,"subset-DFA states",n,"time",round(time.time()-t0))
import pickle; pickle.dump((n,edges),open(sys.argv[1]+"/dfa%d.pkl"%k,"wb"))

adj=[[] for _ in range(n)]
for a,b,_ in edges: adj[a].append(b)
# iterative Tarjan
idx=[-1]*n; low=[0]*n; on=[False]*n; st=[]; lab=[-1]*n; cnt=0; nc=0
for root in range(n):
    if idx[root]!=-1: continue
    work=[(root,0)]
    while work:
        v,pi=work.pop()
        if pi==0: idx[v]=low[v]=cnt; cnt+=1; st.append(v); on[v]=True
        rec=False
        for j in range(pi,len(adj[v])):
            w=adj[v][j]
            if idx[w]==-1: work.append((v,j+1)); work.append((w,0)); rec=True; break
            elif on[w]: low[v]=min(low[v],idx[w])
        if rec: continue
        if low[v]==idx[v]:
            while True:
                w=st.pop(); on[w]=False; lab[w]=nc
                if w==v: break
            nc+=1
        if work: u=work[-1][0]; low[u]=min(low[u],low[v])
from collections import defaultdict
comps=defaultdict(list)
for v in range(n): comps[lab[v]].append(v)
res=[]
for c,vs in comps.items():
    loc={v:i for i,v in enumerate(vs)}
    E=[(loc[a],loc[b]) for a in vs for b in adj[a] if lab[b]==c]
    if not E: continue
    term=all(lab[b]==c for a in vs for b in adj[a])
    if len(E)==len(vs): rad=1.0
    elif len(vs)<6000:
        A=np.zeros((len(vs),len(vs)))
        for a,b in E: A[a,b]+=1
        rad=max(abs(np.linalg.eigvals(A)))
    else:
        ea=np.array([e[0] for e in E]); eb=np.array([e[1] for e in E]); x=np.ones(len(vs))
        for it in range(200000):
            y=np.bincount(ea,weights=x[eb],minlength=len(vs))+0.5*x   # shifted to kill periodicity
            r=y.sum()/x.sum(); x=y/y.sum()
        rad=r-0.5
    res.append((len(vs),round(float(rad),5),term))
print(sorted(res))
