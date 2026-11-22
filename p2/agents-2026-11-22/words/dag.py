import pickle,sys,numpy as np
from scc import sccs
k=int(sys.argv[1]); mt,s0=pickle.load(open(f"min{k}.pkl","rb"))
comps=sccs(mt); cid={}
for i,c in enumerate(comps):
    for v in c: cid[v]=i
nt=[i for i,c in enumerate(comps) if len(c)>1 or c[0] in mt[c[0]]]
# reachability between nontrivial comps
N=len(mt)
def reach(src):
    seen=set(src); st=list(src)
    while st:
        v=st.pop()
        for w in mt[v]:
            if w>=0 and w not in seen: seen.add(w); st.append(w)
    return seen
def cyc(c):
    cs=set(c); v=c[0]; w=[]
    if len(c)>60: return ""
    for _ in range(len(c)):
        for a in (0,1):
            if mt[v][a] in cs: w.append(str(a)); v=mt[v][a]; break
    return "".join(w)
def lam(c):
    cs=set(c); ix={v:i for i,v in enumerate(c)}; M=np.zeros((len(c),len(c)))
    for v in c:
        for w in mt[v]:
            if w in cs: M[ix[v],ix[w]]+=1
    return max(abs(np.linalg.eigvals(M)))
names={i:"C%d(size %d, lam %.4f%s)"%(j,len(comps[i]),lam(comps[i]),"" if lam(comps[i])>1.0001 else ", cycle "+cyc(comps[i])) for j,i in enumerate(nt)}
for i in nt:
    r=reach(comps[i]); tgt=[names[j] for j in nt if j!=i and comps[j][0] in r]
    print(names[i],"->",tgt)
print("start reaches all:",all(comps[j][0] in reach([s0]) for j in nt))
