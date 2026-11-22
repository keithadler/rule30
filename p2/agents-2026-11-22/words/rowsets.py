# Closed sets of right rows (cells 1,2,3,...) as minimal DFAs (prefix-closed, every state live).
# DFA = (trans list of (t0,t1) with -1 dead, start). Canonical form via BFS numbering after minimisation.
def trim_min(trans,start):
    n=len(trans); alive=[True]*n; ch=True
    while ch:
        ch=False
        for i in range(n):
            if alive[i] and not any(t>=0 and alive[t] for t in trans[i]): alive[i]=False; ch=True
    if not alive[start]: return None
    tr=[tuple(t if (t>=0 and alive[t]) else -1 for t in trans[i]) for i in range(n)]
    cls=[0 if alive[i] else -1 for i in range(n)]
    while True:
        sig={}; new=[]
        for i in range(n):
            if not alive[i]: new.append(-1); continue
            key=(cls[i],)+tuple(cls[t] if t>=0 else -1 for t in tr[i])
            new.append(sig.setdefault(key,len(sig)))
        if len(sig)==len(set(c for c in cls if c>=0)): cls=new; break
        cls=new
    # canonical BFS
    rep={}
    for i in range(n):
        if alive[i] and cls[i] not in rep: rep[cls[i]]=i
    order={cls[start]:0}; q=[cls[start]]; out=[]
    j=0
    while j<len(q):
        c=q[j]; j+=1; row=[]
        for t in tr[rep[c]]:
            if t<0: row.append(-1)
            else:
                d=cls[t]
                if d not in order: order[d]=len(q); q.append(d)
                row.append(order[d])
        out.append(tuple(row))
    return tuple(out)
FULL=((0,0),)
def image(D,c):
    """image of row set D under one Rule 30 step with left boundary value c."""
    # NFA state (q,a,b): q = DFA state after reading cells up to x(i), a=x(i-1), b=x(i); emits x'(i) on reading x(i+1)=z
    init=frozenset((D[0][x],c,x) for x in (0,1) if D[0][x]>=0)
    ids={init:0}; sets=[init]; trans=[]
    i=0
    while i<len(sets):
        S=sets[i]; row=[]
        for o in (0,1):
            T=set()
            for (q,a,b) in S:
                for z in (0,1):
                    if (a ^ (b|z))==o and D[q][z]>=0: T.add((D[q][z],b,z))
            if not T: row.append(-1); continue
            T=frozenset(T)
            if T not in ids: ids[T]=len(sets); sets.append(T)
            row.append(ids[T])
        trans.append(tuple(row)); i+=1
    return trim_min(trans,0)
def restrict(D,prefix):
    """rows of D beginning with prefix (string)"""
    n=len(prefix); trans=[]; q=0
    # chain states then join D
    path=[0]
    for ch in prefix:
        q=D[q][int(ch)]
        if q<0: return None
        path.append(q)
    off=n
    trans=[]
    for j,ch in enumerate(prefix):
        row=[-1,-1]; row[int(ch)]= j+1 if j+1<n else off+path[n]
        trans.append(tuple(row))
    for (a,b) in D: trans.append((a+off if a>=0 else -1, b+off if b>=0 else -1))
    return trim_min(trans,0)
def count(D,L):
    v=[0]*len(D); v[0]=1; out=[]
    for _ in range(L):
        w=[0]*len(D)
        for i,(a,b) in enumerate(D):
            if v[i]:
                if a>=0: w[a]+=v[i]
                if b>=0: w[b]+=v[i]
        v=w; out.append(sum(v))
    return out
if __name__=="__main__":
    import time
    D=FULL; t0=time.time()
    for t in range(1,40):
        D=image(D,(t-1)%2)
        print(t,len(D),count(D,14)[-1],"%.1fs"%(time.time()-t0),flush=True)
        if len(D)>200000 or time.time()-t0>120: break
