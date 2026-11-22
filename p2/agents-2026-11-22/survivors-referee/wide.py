# try to break the classification beyond width 17, and build the e-symbol DFA
import random,sys
sys.path.insert(0,'.')
S='../survivors/'
def load(name):
    k=None;C=set()
    for ln in open(S+f'cert_{name}.txt'):
        if ln[0]=='#': k=int(ln.split('k=')[1].split()[0]);continue
        a,b=ln.split();C.add((int(a),int(b)))
    return k,C
sets={n:load(n) for n in ('T35','T2','T2b','T2c','T25')}
random.seed(7)
res={};un=[]
for trial in range(3000):
    w=random.randint(18,48);R=random.getrandbits(w)|1<<(w-1);ph=random.randint(0,1)
    row=R;ent=None
    for t in range(6000):
        c=(t+ph)&1
        for n,(k,C) in sets.items():
            if (c,row&((1<<k)-1)) in C: ent=n;break
        if ent:break
        row=((row<<1)|c)^(row|(row>>1))
    if ent:res[ent]=res.get(ent,0)+1
    else:
        un.append((w,R,ph))
        e=[];
        for t2 in range(400):
            c=(6000+t2+ph)&1
            if c==0:e.append(row&1)
            row=((row<<1)|c)^(row|(row>>1))
        ones=[i for i,v in enumerate(e) if v];print('unclassified w',w,'ph',ph,'late gaps',[b-a for a,b in zip(ones,ones[1:])][:20])
print(res,'unclassified',len(un))
