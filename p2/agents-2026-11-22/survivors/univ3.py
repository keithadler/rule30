import sys,collections
from multiprocessing import Pool
from check import load
sets={}
for n in ("T35","T2","T25","T2b","T2c"):
    k,C=load(f"cert_{n}.txt"); sets[n]=(k,(1<<k)-1,C)
W=int(sys.argv[1]); TM=int(sys.argv[2])
def job(args):
    ph,lo,hi=args; out=[]
    for R in range(lo,hi):
        row=R; ent=None
        for t in range(TM):
            c=(t+ph)&1
            for n,(k,M,C) in sets.items():
                if (c,row&M) in C: ent=(n,t); break
            if ent: break
            row=((row<<1)|c)^(row|(row>>1))
        out.append((ph,R,ent))
    return out
if __name__=="__main__":
    jobs=[(ph,lo,min(lo+256,1<<W)) for ph in (0,1) for lo in range(0,1<<W,256)]
    res=collections.Counter(); worst={}; un=[]
    with Pool(8) as p:
        for o in p.imap_unordered(job,jobs):
            for ph,R,ent in o:
                if ent is None: un.append((ph,R)); res['none']+=1
                else:
                    res[ent[0]]+=1
                    if ent[1]>worst.get(ent[0],(0,))[0]: worst[ent[0]]=(ent[1],ph,R)
    print("right halves of width <=",W,"both phases, up to",TM,"steps:",dict(res))
    print("latest entry per trap (time, phase, R):",worst)
    print("not entered:",len(un),sorted(un)[:20])
