import sys; sys.path.insert(0,sys.argv[1])
from ref import *
k=18; u0="01010000100001001"
S0=after(u0,k); ids={S0.tobytes():0}; sets=[S0]; trans=[]; i=0
while i<len(sets):
    row=[]
    for a in (0,1):
        T=read(sets[i],a,k)
        if len(T)==0: row.append(-1); continue
        key=T.tobytes()
        if key not in ids: ids[key]=len(sets); sets.append(T)
        row.append(ids[key])
    trans.append(row); i+=1
n=len(sets)
forb=["11","101","00000","10001","1001001","10010000100001001","1001000010010000100100001001"]
# factor language of the component: words readable from some state (all 121 states are in one SCC per t6)
A={("",frozenset(range(n)))}; 
cur={"":frozenset(range(n))}; sft={""}
for L in range(1,41):
    nc={}; ns=set()
    for w,qs in cur.items():
        for a in "01":
            q2=frozenset(trans[q][int(a)] for q in qs)-{-1}
            if q2: nc[w+a]=q2
    for w in sft:
        for a in "01":
            x=w+a
            if not any(x.endswith(f) for f in forb): ns.add(x)
    cur=nc; sft=ns
    if set(cur)!=sft: print("DIFF at length",L,len(cur),len(sft), sorted(sft-set(cur))[:3], sorted(set(cur)-sft)[:3]); break
else: print("factor language == SFT through length 40; count",len(sft))
