import sys
# closure of a strip state (cells 1..k, with time parity) under arbitrary values of cell k+1.
def closure(start,par,k,limit=3_000_000):
    M=(1<<k)-1
    seen={(par,start)}; front=[(par,start)]
    while front:
        nf=[]
        for (p,s) in front:
            for f in (0,1):
                full=s|(f<<k)
                n=(((full<<1)|p)^(full|(full>>1)))&M
                key=(p^1,n)
                if key not in seen: seen.add(key); nf.append(key)
        front=nf
        if len(seen)>limit: return None
    return seen
if __name__=="__main__":
    R=int(sys.argv[1],2); t0=int(sys.argv[2])
    row=R
    for t in range(t0): row=((row<<1)|(t&1))^(row|(row>>1)); row&=(1<<300)-1
    for k in range(4,int(sys.argv[3])+1):
        C=closure(row&((1<<k)-1),t0&1,k)
        if C is None: print(k,"closure > limit"); continue
        tot=2<<k
        # patterns of cells 1..4 at even times when cell1=1
        pats={s&15 for (p,s) in C if p==0 and s&1}
        print(k,"closure size",len(C),"of",tot, "frac %.4f"%(len(C)/tot), "cells1-4 at e=1:",sorted(format(x,'04b')[::-1] for x in pats))
