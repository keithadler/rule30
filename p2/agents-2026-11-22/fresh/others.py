from wall import reach
def step(R,b): return ((R<<1)|b) ^ (R | (R>>1))
for w in ['11011001','01011111','0100010001','0111010001','0000110001','00100010001']:
    R=sum(1<<i for i,c in enumerate(w) if c=='1')
    e=[]
    for t in range(40000):
        if t%2==0: e.append(R&1)
        R=step(R,t&1)
    ones=[i for i,x in enumerate(e) if x]
    g=''.join(str(b-a) for a,b in zip(ones,ones[1:]))
    print(w,'first gaps',g[:40],'last gaps',g[-40:], 'gapset tail',set(g[-2000:]))
    for m in (20,24):
        S=reach(R&((1<<m)-1),m,0)
        print('   closure size m=%d: %d'%(m,len(S)), [len({(p,x&((1<<k)-1)) for p,x in S}) for k in (1,4,8,12,16)])
