import sys; sys.path.insert(0,sys.argv[1])
from ref import *
random.seed(777)
P="11111101001011010000000100"; v="10010010000100001010101"
R=sum(1<<j for j,ch in enumerate(P) if ch=='1')
e=sim_e(R,6000); s=''.join(map(str,e))
print("zero-padded: starts with v:",s.startswith(v)," tail alternating:", s[18:]==("10"*3000)[:6000-18])
bad=0
for i in range(400):
    ext=random.getrandbits(random.choice([5,50,500,4000]))
    s=''.join(map(str,sim_e(R|(ext<<26),1500)))
    if not(s.startswith(v) and s[18:]==("10"*800)[:1500-18]): bad+=1
print("random extensions bad:",bad)
# rigorous: sparse automaton from singleton prefix, k=26
def lockcheck(S,k,first):
    # S: state set at a time where next symbol expected = first; check forced alternation forever by inclusion
    hist=[]; exp=first
    for n in range(4000):
        b=S&np.uint64(1)
        if not np.all(b==np.uint64(exp)): return ("NOT forced at",n,len(S))
        for m,(T,ex) in enumerate(hist):
            if ex==exp and len(S)<=len(T) and np.all(np.isin(S,T)): return ("LOCKED: T_%d subset of T_%d"%(n,m),len(S))
        hist.append((S,exp)); hist=hist[-6:]
        S=read(S,exp,k); exp^=1
    return ("no closure",len(S))
for k in (26,):
    S=np.array([R],dtype=np.uint64); out=[]
    for n in range(18):
        b=S&np.uint64(1); assert np.all(b==b[0]),("not forced in prefix",n); out.append(int(b[0])); S=read(S,int(b[0]),k)
    print("k=26 from prefix P forced e[0:18]=",''.join(map(str,out)), "sizes",len(S), lockcheck(S,k,1))
for k in (16,18,20,22):
    S=after(v,k); print("k",k,"|S after v|",len(S), lockcheck(S,k,0) if len(S) else "empty")
