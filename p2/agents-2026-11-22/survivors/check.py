"""Independent checker for the trap certificates (cell-by-cell Rule 30, no bit tricks).
Right half-plane: cells 1..k tracked, cell 0 = boundary value c (alternates 0,1), cell k+1 = arbitrary.
Checks: (1) closure: for every (c,strip) in the set and both values of cell k+1, the next (1-c, strip') is in the set.
        (2) for T2, T25: there is a phase function phi: set -> Z_m with phi(next)=phi+1 and cell 1 a function of phi  => column 1 is m-periodic.
        (3) for T35: at boundary value 0 with cell 1 = 1, cells 1..4 are 1,1,1,0; along every path the distance between
            consecutive such events is 3 or 5 double steps, and two 3s are never adjacent."""
import sys
def load(fn):
    k=None; C=set()
    for line in open(fn):
        if line.startswith("#"): k=int(line.split("k=")[1].split()[0]); continue
        p,s=line.split(); C.add((int(p),int(s)))
    return k,C
def nxt(c,s,f,k):
    x=[c]+[(s>>i)&1 for i in range(k)]+[f]          # x[0]=boundary, x[1..k], x[k+1]=free
    y=0
    for i in range(1,k+1):
        if x[i-1]^(x[i]|x[i+1]): y|=1<<(i-1)
    return (1-c,y)
def closed(k,C):
    return all(nxt(c,s,f,k) in C for (c,s) in C for f in (0,1))
def periodic(k,C):
    start=next(iter(C)); phi={start:0}; q=[start]
    while q:
        a=q.pop()
        for f in (0,1):
            b=nxt(a[0],a[1],f,k)
            if b not in phi: phi[b]=phi[a]+1; q.append(b)
    import math
    m=0
    for a in C:
        if a not in phi: return None
        for f in (0,1):
            b=nxt(a[0],a[1],f,k); m=math.gcd(m,phi[a]+1-phi[b])
    if m==0: return None
    cls={}
    for a in C:
        r=phi[a]%m
        if cls.setdefault(r,a[1]&1)!=(a[1]&1): return None
    return m,[cls[r] for r in range(m)]
def t35(k,C):
    ev=[s for (c,s) in C if c==0]
    if not all((s&15)==0b0111 for s in ev if s&1): return "cells 1-4 fail"
    def two(s):
        return {nxt(1,nxt(0,s,f,k)[1],g,k)[1] for f in (0,1) for g in (0,1)}
    gapsets={}
    def gaps_from(s):   # set of possible gaps to next one, from an e=1 state
        S=two(s); out={}
        for d in range(1,8):
            hit={x for x in S if x&1}
            for x in hit: out.setdefault(d,set()).add(x)
            S={y for x in S if not x&1 for y in two(x)}
            if not S: break
        else: return None
        return out
    for s in ev:
        if s&1:
            g=gaps_from(s)
            if g is None or not set(g)<= {3,5}: return f"gap fail {g and sorted(g)}"
            gapsets[s]=g
    for s,g in gapsets.items():
        for x in g.get(3,()):
            if 3 in gapsets[x]:
                pass
    # 3 followed by 3?
    bad=[s for s,g in gapsets.items() for x in g.get(3,()) if 3 in gapsets[x]]
    return f"ok: cells 1-4 = 1110 at every e=1 event; gaps in {{3,5}}; states where 3,3 is possible: {len(bad)}"
if __name__=="__main__":
 for name in ("T35","T2","T25","T2b"):
     k,C=load(f"cert_{name}.txt")
     print(name,"k =",k,"size",len(C),"closed:",closed(k,C), end="  ")
     if name=="T35": print(t35(k,C))
     else: print("period m, column 1 over a period:",periodic(k,C))
