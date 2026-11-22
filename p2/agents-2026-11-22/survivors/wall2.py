import sys
R=int(sys.argv[1],2); t0=int(sys.argv[2]); k0=int(sys.argv[3]); k1=int(sys.argv[4]); T=int(sys.argv[5])
row=R
for t in range(t0): row=((row<<1)|(t&1))^(row|(row>>1)); row&=(1<<400)-1
for k in range(k0,k1+1):
    M=(1<<k)-1
    S={row&M}; res="undecided"; seen={}
    for t in range(t0,t0+T):
        y={s&1 for s in S}
        if len(y)>1: res=f"col 1 ambiguous at +{t-t0}, |S|={len(S)}"; break
        key=(t&1,frozenset(S))
        if key in seen: res=f"CLOSED cycle: set at +{t-t0} equals set at +{seen[key]-t0}, |S|={len(S)}"; break
        seen[key]=t
        c=t&1; N=set()
        for s in S:
            for f in (0,1):
                full=s|(f<<k); N.add((((full<<1)|c)^(full|(full>>1)))&M)
        S=N
        if len(S)>300000: res=f"set too big at +{t-t0}"; break
    print(k,res,flush=True)
