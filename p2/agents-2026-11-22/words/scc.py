import numpy as np, sys, pickle
from autom import dfa
sys.setrecursionlimit(1000000)
def minimize(trans):
    N=len(trans); cls=[0]*N
    while True:
        sig={}; new=[]
        for i,(a,b) in enumerate(trans):
            key=(cls[i], cls[a] if a>=0 else -1, cls[b] if b>=0 else -1)
            new.append(sig.setdefault(key,len(sig)))
        if len(sig)==len(set(cls)): break
        cls=new
    M=len(set(new)); mt=[None]*M
    for i,(a,b) in enumerate(trans):
        mt[new[i]]=(new[a] if a>=0 else -1, new[b] if b>=0 else -1)
    return mt,new[0]
def sccs(tr):
    N=len(tr); idx=[-1]*N; low=[0]*N; on=[False]*N; st=[]; out=[]; c=[0]
    def dfs(v):
        # iterative
        stack=[(v,0)]; idx[v]=low[v]=c[0]; c[0]+=1; st.append(v); on[v]=True
        while stack:
            v,i=stack.pop()
            ch=[w for w in tr[v] if w>=0]
            if i<len(ch):
                stack.append((v,i+1)); w=ch[i]
                if idx[w]<0:
                    idx[w]=low[w]=c[0]; c[0]+=1; st.append(w); on[w]=True; stack.append((w,0))
                elif on[w]: low[v]=min(low[v],idx[w])
            else:
                for w in ch:
                    if on[w]: low[v]=min(low[v],low[w])
                if low[v]==idx[v]:
                    comp=[]
                    while True:
                        w=st.pop(); on[w]=False; comp.append(w)
                        if w==v: break
                    out.append(comp)
    for v in range(N):
        if idx[v]<0: dfs(v)
    return out
if __name__=="__main__":
    k=int(sys.argv[1])
    trans,sets=dfa(k)
    mt,s0=minimize(trans)
    pickle.dump((mt,s0),open(f"min{k}.pkl","wb"))
    comps=sccs(mt)
    print("k",k,"dfa",len(trans),"min",len(mt),"sccs",len(comps))
    for comp in comps:
        cs=set(comp)
        nontriv = len(comp)>1 or comp[0] in mt[comp[0]]
        if not nontriv: continue
        ix={v:i for i,v in enumerate(comp)}
        M=np.zeros((len(comp),len(comp)))
        for v in comp:
            for w in mt[v]:
                if w in cs: M[ix[v],ix[w]]+=1
        lam=max(abs(np.linalg.eigvals(M)))
        # sample cycle word if lam==1
        desc=""
        if len(comp)<=40:
            v=comp[0]; w=[]
            for _ in range(len(comp)):
                for a in (0,1):
                    if mt[v][a] in cs: w.append(str(a)); v=mt[v][a]; break
            desc="".join(w)
        print("  scc size",len(comp),"lambda %.5f"%lam,desc)
