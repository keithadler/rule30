import random, math, sys
S='/private/tmp/claude-503/-Users-keith--claude-spares-spare-3ciIQZ/e8e1f6d5-024e-4316-83aa-1515bfb57a04/scratchpad/agents/survivors/'
R30=[(30>>n)&1 for n in range(8)]
def load(name):
    k=None;C=set()
    for ln in open(S+f'cert_{name}.txt'):
        if ln[0]=='#':
            k=int(ln.split('k=')[1].split()[0]);continue
        a,b=ln.split();C.add((int(a),int(b)))
    return k,C
def step(c,s,f,k):
    cells=[c]+[(s>>i)&1 for i in range(k)]+[f]
    out=0
    for i in range(1,k+1):
        out|=R30[cells[i-1]*4+cells[i]*2+cells[i+1]]<<(i-1)
    return (1-c,out)
sets={}
for name in ('T35','T2','T2b','T2c','T25'):
    k,C=load(name); sets[name]=(k,C)
    succ={a:{step(a[0],a[1],f,k) for f in (0,1)} for a in C}
    cl=all(b in C for a in C for b in succ[a])
    print(name,'k',k,'size',len(C),'closed',cl, 'both parities', {a[0] for a in C})
    if name=='T35':
        ev=[a for a in C if a[0]==0 and a[1]&1]
        print(' e=1 events',len(ev),'cells1-4 patterns',{a[1]&15 for a in ev})
        # gaps: from each event state, explore
        gapmap={}
        for a in ev:
            cur={a}; g={}
            for d in range(1,40):
                n2=set()
                for x in cur:
                    for y in succ[x]:
                        n2|=succ[y]
                hit={x for x in n2 if x[1]&1}
                if hit: g[d]=hit
                cur=n2-hit
                if not cur: break
            else: print('  UNBOUNDED zero run from',a)
            gapmap[a]=g
        print(' gap values',sorted({d for g in gapmap.values() for d in g}))
        print(' 3 then 3 possible:',sum(1 for a,g in gapmap.items() for x in g.get(3,()) if 3 in gapmap[x]))
        # min number of 5s between 3s
        # cell 5 decides?
        print(' cell5 vs next gap:',{((a[1]>>4)&1,tuple(sorted(g))) for a,g in gapmap.items()})
        # e-language: NFA over event graph, symbols = gaps; subset construction
        init=frozenset(ev)
        def dstep(S,d):
            return frozenset(x for a in S for x in gapmap[a].get(d,()))
        seen={init:0}; q=[init]; trans={}
        while q:
            A=q.pop()
            for d in (3,5):
                B=dstep(A,d)
                if not B: continue
                trans[(A,d)]=B
                if B not in seen: seen[B]=len(seen); q.append(B)
        print(' subset DFA (gap alphabet) states',len(seen))
        # count words of n gaps, growth per gap; convert to per e-symbol entropy via generating function: find lambda with sum over paths lambda^-len
        import numpy as np
        n=len(seen); 
        def spec(lam):
            M=np.zeros((n,n))
            for (A,d),B in trans.items(): M[seen[A],seen[B]]+=lam**(-d)
            return max(abs(np.linalg.eigvals(M)))
        lo,hi=1.0001,2.0
        for _ in range(60):
            mid=(lo+hi)/2
            if spec(mid)>1: lo=mid
            else: hi=mid
        print(' growth per e-symbol',lo,'bits',math.log2(lo))
        # periodic words: all-5s in language?
        A=init
        for i in range(5000):
            A=dstep(A,5)
            if not A: break
        print(' all-5s word of length 5000 gaps allowed:',bool(A))
    else:
        for m in (2,4,8,14,28):
            ok=True
            for a in C:
                cur={a}
                for _ in range(m): cur={y for x in cur for y in succ[x]}
                if any((x[1]&1)!=(a[1]&1) for x in cur): ok=False;break
            print('  cell1 period',m,ok)
        # e sequence along one path
        a=min(x for x in C if x[0]==0); seq=[]
        for _ in range(28):
            if a[0]==0: seq.append(a[1]&1)
            a=min(succ[a])
        print('  e sample',seq)
# random full simulations of right half-plane with alternating boundary
random.seed(20261121)
def run(R,ph,T):
    row=R  # bit i-1 = cell i
    hist=[]
    for t in range(T):
        c=(t+ph)&1
        hist.append((c,row))
        row=((row<<1)|c)^(row|(row>>1))
    return hist
viol=0; entered={}; never=[]
for trial in range(400):
    w=random.randint(1,60); R=random.getrandbits(w); ph=random.randint(0,1)
    T=4000
    h=run(R,ph,T)
    first=None
    for name,(k,C) in sets.items():
        M=(1<<k)-1; inside=False
        for t,(c,row) in enumerate(h):
            m=(c,row&M) in C
            if inside and not m: viol+=1; print('VIOLATION',name,w,R,ph,t); break
            if m and not inside:
                inside=True
                if first is None or t<first[1]: first=(name,t)
    if first is None: never.append((w,R,ph))
    else:
        entered[first[0]]=entered.get(first[0],0)+1
        # check e behaviour after entry
        name,t0=first
        e=[row&1 for (c,row) in h[t0:] if c==0]
        ones=[i for i,v in enumerate(e) if v]
        gaps=[b-a for a,b in zip(ones,ones[1:])]
        if name=='T35':
            if set(gaps)-{3,5} or any(a==3 and b==3 for a,b in zip(gaps,gaps[1:])): viol+=1; print('GAPVIOL',w,R,ph)
            for (c,row) in h[t0:]:
                if c==0 and row&1 and row&15!=7: viol+=1; print('1110 VIOL'); break
        elif name=='T25':
            if any(g not in (2,5) for g in gaps): viol+=1; print('T25 gapviol',set(gaps))
        else:
            if set(gaps)!={2}: viol+=1; print('T2 gapviol',set(gaps))
print('random sims: violations',viol,'entered',entered,'never entered in 4000 steps',len(never))
for x in never[:10]: print('  never:',x[0],bin(x[1]),x[2])
