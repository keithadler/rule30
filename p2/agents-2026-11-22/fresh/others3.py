def step(R,b): return ((R<<1)|b) ^ (R | (R>>1))
for w in ['10011001001','100110010011']:
    R=sum(1<<i for i,c in enumerate(w) if c=='1')
    e=[];rows=[]
    T=40000
    for t in range(T):
        if t%2==0: e.append(R&1)
        rows.append(R); R=step(R,t&1)
    ones=[i for i,x in enumerate(e) if x]
    g=''.join(str(b-a) for a,b in zip(ones,ones[1:]))
    print(w,'first',g[:30],'last',g[-30:],'tail set',set(g[-3000:]))
    for P in (2,4,8,14,16,28,56):
        k=1
        while k<200 and all(((rows[t]>>(k-1))&1)==((rows[t+P]>>(k-1))&1) for t in range(T-3000,T-P)): k+=1
        print('  period',P,'strip width',k-1)
    print('  row at t=30000:',''.join(str((rows[30000]>>k)&1) for k in range(80)))
