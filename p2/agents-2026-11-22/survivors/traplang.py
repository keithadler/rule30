import sys
from trap import closure
import numpy as np
R=int(sys.argv[1],2); t0=int(sys.argv[2]); k=int(sys.argv[3]); NMAX=int(sys.argv[4])
row=R
for t in range(t0): row=((row<<1)|(t&1))^(row|(row>>1)); row&=(1<<300)-1
C=closure(row&((1<<k)-1),t0&1,k)
M=(1<<k)-1
def step(s,p,f):
    full=s|(f<<k); return (((full<<1)|p)^(full|(full>>1)))&M
# double step from even-time states: emits e = cell1 of s (even time). successors after two steps (4 choices)
ev=[s for (p,s) in C if p==0]
succ={}
for s in ev:
    succ[s]={step(step(s,0,f),1,g) for f in (0,1) for g in (0,1)}
print("k",k,"trap states",len(C),"even-time states",len(ev))
# subset construction on words of e
start=frozenset(ev)
from collections import defaultdict
ids={start:0}; trans=[]; queue=[start]
i=0
while i<len(queue):
    S=queue[i]; i+=1
    row_t=[-1,-1]
    for b in (0,1):
        T=set()
        for s in S:
            if (s&1)==b: T|=succ[s]
        if T:
            T=frozenset(T)
            if T not in ids: ids[T]=len(queue); queue.append(T)
            row_t[b]=ids[T]
    trans.append(row_t)
    if len(queue)>200000: print("subset blowup"); sys.exit()
n=len(queue); print("DFA states",n)
# count words by length
v=np.zeros(n,dtype=object); v[0]=1
counts=[]
A=defaultdict(int)
for L in range(1,NMAX+1):
    w=np.zeros(n,dtype=object)
    for i in range(n):
        if v[i]:
            for b in (0,1):
                j=trans[i][b]
                if j>=0: w[j]+=v[i]
    v=w; counts.append(int(v.sum()))
print("words by length:",counts[:40])
print("ratio at end: %.5f"%(counts[-1]/counts[-2]), " (%.5f per 10)"%((counts[-1]/counts[-11])**0.1))
# gap set / structure: enumerate short words not containing ... print all words of length 24 as gap sequences if few
def words(L):
    out=[]
    def rec(i,w):
        if len(w)==L: out.append(w); return
        for b in (0,1):
            j=trans[i][b]
            if j>=0: rec(j,w+str(b))
    rec(0,""); return out
import math
print("entropy bits/symbol ~ %.5f"%math.log2(counts[-1]/counts[-2]))
import pickle; pickle.dump((trans,),open(f"dfa_k{k}.pkl","wb"))
