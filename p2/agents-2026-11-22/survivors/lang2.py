import pickle,sys
k=int(sys.argv[1]); L=int(sys.argv[2])
(trans,)=pickle.load(open(f"dfa_k{k}.pkl","rb"))
n=len(trans)
# recurrent part: find states reachable after long time & that can continue forever: compute SCCs crudely via reach sets
import itertools
# words of length L starting from any state reachable after 200 steps (eventual language)
cur={0}
for _ in range(300): cur={trans[i][b] for i in cur for b in (0,1) if trans[i][b]>=0}
print("states reachable at step 300:",len(cur),"of",n)
ws=set()
def rec(i,w):
    if len(w)==L: ws.add(w); return
    for b in (0,1):
        j=trans[i][b]
        if j>=0: rec(j,w+str(b))
for i in cur: rec(i,"")
gapseqs=set()
for w in ws:
    pos=[i for i,ch in enumerate(w) if ch=='1']
    gapseqs.add(tuple(b-a for a,b in zip(pos,pos[1:])))
allg=set(g for s in gapseqs for g in s)
print("eventual words of length",L,":",len(ws),"gap values:",sorted(allg))
# 3-3 distances: min number of 5s between 3s; and patterns between
import collections
between=collections.Counter()
for s in gapseqs:
    idx=[i for i,g in enumerate(s) if g==3]
    for a,b in zip(idx,idx[1:]): between[b-a-1]+=1
print("number of 5s between consecutive 3s (seen values):",sorted(between))
