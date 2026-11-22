import sys
# nondeterministic strip: cells 1..k, cell k+1 free each step. Start from the gap-2 attractor window at time t0.
def step(row,c,k,free):
    full=row|(free<<k)
    n=((full<<1)|c)^(full|(full>>1))
    return n&((1<<k)-1)
R=int(sys.argv[1],2); t0=int(sys.argv[2]); T=int(sys.argv[4])
for k in range(4,int(sys.argv[3])+1):
    row=R
    for t in range(t0):
        row=((row<<1)|(t&1))^(row|(row>>1))
    S={row&((1<<k)-1)}; res="deterministic for all T"
    seen=set()
    for t in range(t0,t0+T):
        y={s&1 for s in S}
        if len(y)>1: res=f"col 1 ambiguous at t={t} (+{t-t0}), |S|={len(S)}"; break
        key=(t%4,frozenset(S))
        if key in seen: res=f"CLOSED invariant set reached at t={t}, |S|={len(S)}: PROOF of wall"; break
        seen.add(key)
        c=t&1
        S={step(s,c,k,f) for s in S for f in (0,1)}
    print(k,res)
