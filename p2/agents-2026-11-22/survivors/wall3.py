import sys
R=int(sys.argv[1]); ph=int(sys.argv[2]); t0=int(sys.argv[3])
row=R
for t in range(t0): row=((row<<1)|((t+ph)&1))^(row|(row>>1)); row&=(1<<400)-1
for k in range(int(sys.argv[4]),int(sys.argv[5])+1):
    M=(1<<k)-1
    S={row&M}; res="undecided"; seen={}
    for t in range(t0,t0+3000):
        c=(t+ph)&1
        if len({s&1 for s in S})>1: res=f"ambiguous at +{t-t0}"; break
        key=(c,frozenset(S))
        if key in seen: res=f"CLOSED period {t-seen[key]} |S|={len(S)}"; break
        seen[key]=t; N=set()
        for s in S:
            for f in (0,1):
                full=s|(f<<k); N.add((((full<<1)|c)^(full|(full>>1)))&M)
        S=N
        if len(S)>200000: res="too big"; break
    print(k,res,flush=True)
    if res.startswith("CLOSED"): break
