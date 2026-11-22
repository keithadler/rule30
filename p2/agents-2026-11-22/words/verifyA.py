import pickle,random,sys
from repeatfit import evec
from scc import sccs, minimize
forb=pickle.load(open("s34_forb.pkl","rb"))
mt,s0=pickle.load(open("min18.pkl","rb"))
c=[c for c in sccs(mt) if len(c)==34][0]; cs=set(c)
# (1) language of SCC == language of SFT(forb)?  compare minimal DFAs of factor languages
def dfa_of_scc():
    start=frozenset(cs); ids={start:0}; sets=[start]; tr=[]
    i=0
    while i<len(sets):
        row=[]
        for a in (0,1):
            T=frozenset(mt[v][a] for v in sets[i] if mt[v][a] in cs)
            if not T: row.append(-1); continue
            if T not in ids: ids[T]=len(sets); sets.append(T)
            row.append(ids[T])
        tr.append(row); i+=1
    return tr
def dfa_of_sft():
    M=max(map(len,forb))-1
    ids={"":0}; ws=[""]; tr=[]; i=0
    while i<len(ws):
        row=[]
        for a in "01":
            x=ws[i]+a
            if any(x.endswith(f) for f in forb): row.append(-1); continue
            x=x[-M:]
            if x not in ids: ids[x]=len(ws); ws.append(x)
            row.append(ids[x])
        tr.append(row); i+=1
    return tr
def canon(tr):
    m,s=minimize(tr)
    order={s:0}; q=[s]; out=[]; j=0
    while j<len(q):
        v=q[j]; j+=1; row=[]
        for t in m[v]:
            if t<0: row.append(-1)
            else:
                if t not in order: order[t]=len(q); q.append(t)
                row.append(order[t])
        out.append(tuple(row))
    return tuple(out)
A=canon(dfa_of_scc()); B=canon(dfa_of_sft())
print("factor language of the 34-state component == SFT with the 7 forbidden words:",A==B,len(A),len(B))
# (2) real data: soundness of A_18 and the absorbing claim
u0="01010000100001001"
random.seed(7); nrows=0; hits=0; viol=0; dead=0; ins34=0
def test(e):
    global hits,viol,dead,ins34
    s="".join(map(str,e))
    v=s0
    for i,ch in enumerate(s):
        v=mt[v][int(ch)]
        if v<0: dead+=1; break
    if v in cs: ins34+=1
    j=s.find(u0)
    if j>=0:
        hits+=1
        rest=s[j+len(u0)-8:]   # overlap so that forbidden words straddling are not missed? only future matters: check from end of u0 minus (0)
        rest=s[j+len(u0):]
        if any(f in rest for f in forb): viol+=1
for trial in range(3000):
    W=700
    R=random.getrandbits(W) if trial%3 else random.getrandbits(random.randint(1,40))
    N=300 if trial%3 else 2000
    e=evec(R,N) if trial%3==0 else evec(R,N)[:W//2-2]
    test(e); nrows+=1
print("rows",nrows,"A_18 rejected:",dead,"contain u0:",hits,"S34 violation after u0:",viol,"end in S34 states:",ins34)
