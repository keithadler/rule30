import pickle,sys
from scc import sccs
from collections import deque
from repeatfit import evec
for k in (20,22,24):
    mt,s0=pickle.load(open(f"min{k}.pkl","rb"))
    comps=sccs(mt)
    term=[c for c in comps if len(c)==2 and all((w<0 or w in c) for v in c for w in mt[v])]
    if not term: print(k,"no terminal 2-cycle"); continue
    cs=set(term[0])
    dist={s0:""}; q=deque([s0])
    while q:
        v=q.popleft()
        for a in (0,1):
            w=mt[v][a]
            if w>=0 and w not in dist: dist[w]=dist[v]+str(a); q.append(w)
    ent=sorted((len(dist[v]),dist[v]) for v in cs if v in dist)
    print(k,"terminal (10) cycle; shortest entering words:",ent)
    if k==20:
        mt12,s12,cs12=mt,s0,cs
# which finite right halves of width<=8 provably give gap 2 forever (e enters the terminal cycle of A_12)?
hits=[]
for R in range(1,256):
    e=evec(R,200); v=s12
    for i,x in enumerate(e):
        v=mt12[v][x]
        if v in cs12: hits.append((R,i)); break
print("right halves of width<=8 whose e provably becomes 1010... forever:",len(hits),hits)
