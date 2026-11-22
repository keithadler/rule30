import sys; sys.path.insert(0,sys.argv[1])
from ref import *
# empty right half
N=30000
e=sim_e(0,N); s=''.join(map(str,e))
ones=[i for i,c in enumerate(e) if c]; gaps=[b-a for a,b in zip(ones,ones[1:])]
u0="01010000100001001"; p=s.find(u0); print("u0 first at",p,"end",p+len(u0))
tail=s[p+len(u0):]
for f in ["11","101","00000","10001","1001001","10010000100001001","1001000010010000100100001001"]: print(f, f in tail)
occ=[i for i in range(len(gaps)-2) if gaps[i:i+3]==[3,5,3]]
print("gaps total",len(gaps),"3,5,3 occurrences",len(occ),"first gap idx",occ[:3],"e-pos",[ones[i] for i in occ[:3]])
print("first gaps",gaps[:50])
# random rows
random.seed(99); cont=0; viol=0
for i in range(1500):
    R=random.getrandbits(random.choice([8,20,60,3000]))
    s=''.join(map(str,sim_e(R,700))); p=s.find(u0)
    if p>=0:
        cont+=1; tail=s[p+len(u0):]
        if any(f in tail for f in ["11","101","00000","10001","1001001","10010000100001001","1001000010010000100100001001"]): viol+=1
print("random rows containing u0",cont,"violations",viol)
