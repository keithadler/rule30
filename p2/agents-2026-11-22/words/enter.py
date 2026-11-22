import pickle,sys
from scc import sccs
from collections import deque
k=int(sys.argv[1]); mt,s0=pickle.load(open(f"min{k}.pkl","rb"))
comps=sccs(mt)
c0=[c for c in comps if len(c)==34][0]; cs=set(c0)
# BFS shortest words from s0 into cs; list all minimal-length ones and a few longer
def gapstr(w):
    return w
dist={s0:""}; q=deque([s0]); found=[]
while q:
    v=q.popleft()
    for a in (0,1):
        w=mt[v][a]
        if w<0 or w in dist: continue
        dist[w]=dist[v]+str(a); q.append(w)
ent=sorted((len(dist[v]),dist[v]) for v in cs if v in dist)
print(k,"shortest words reaching S34 states:",ent[:6])
# entering words: all words u (len<=L) with delta(s0,u) in S34 and no proper prefix in S34, enumerated
L=int(sys.argv[2]); res=[]
def dfs(v,w):
    if v in cs: res.append(w); return
    if len(w)>=L: return
    for a in (0,1):
        if mt[v][a]>=0: dfs(mt[v][a],w+str(a))
dfs(s0,"")
print(" number of minimal entering words of length <=",L,":",len(res))
# minimal factors: words u such that from EVERY state of the DFA from which u is readable, we land in S34
def forcing(u):
    ok=False
    for v in range(len(mt)):
        x=v
        for ch in u:
            x=mt[x][int(ch)]
            if x<0: break
        if x<0: continue
        ok=True
        if x not in cs: return False
    return ok
cand=sorted(set(r for r in res), key=len)
# try suffixes of entering words as universal forcing factors
best=set()
for r in cand[:400]:
    for i in range(len(r)-1,-1,-1):
        if forcing(r[i:]):
            best.add(r[i:]); break
bl=sorted(best,key=len)
print(" forcing factors (from any state):",bl[:12])
