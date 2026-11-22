import sys,pickle
from trap import closure
def state(R,t0):
    row=R
    for t in range(t0): row=((row<<1)|(t&1))^(row|(row>>1)); row&=(1<<300)-1
    return row
T35=closure(state(0,4000)&0xFFFF,0,16)
T2=closure(state(0b100000,4000)&((1<<19)-1),0,19)
pickle.dump((sorted(T35),sorted(T2)),open("traps.pkl","wb"))
print(len(T35),len(T2))
W=int(sys.argv[1]); TM=int(sys.argv[2])
import collections
res=collections.Counter(); worst=(0,None); un=[]
hist=collections.Counter()
for ph in (0,1):
    for R in range(1<<W):
        row=R; ent=None
        for t in range(TM):
            c=(t+ph)&1
            if (c,row&0xFFFF) in T35: ent=('T35',t); break
            if (c,row&0x7FFFF) in T2: ent=('T2',t); break
            row=((row<<1)|c)^(row|(row>>1))
        if ent is None: un.append((ph,R)); res['none']+=1
        else:
            res[ent[0]]+=1; hist[ent[1]//100]+=1
            if ent[1]>worst[0]: worst=(ent[1],(ph,R,ent[0]))
print("width<=",W,"both phases:",dict(res),"latest entry:",worst)
print("entry time histogram (per 100 steps):",sorted(hist.items()))
print("unentered sample:",un[:10])
