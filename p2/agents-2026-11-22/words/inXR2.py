# Exact membership of a word v in X_R by lazy ternary search over row prefixes.
import sys
sys.setrecursionlimit(100000)
def trace(val,m,n):
    """row prefix val (bit i-1 = cell i), m cells known, rest unknown. returns list of e(s) in {0,1,None} for s<n"""
    W=2*n+3
    known=(1<<m)-1; x=val; out=[]
    for t in range(2*n):
        if t%2==0:
            out.append((x&1) if (known&1) else None)
            if out[-1] is None: return out
        c=t&1
        l=(x<<1)|c; lk=(known<<1)|1
        r=x>>1; rk=known>>1
        # (x|r) known if both known, or either is a known 1
        ok=(known&rk) | (known&x) | (rk&r)
        orv=(x|r)&ok
        nk=lk&ok
        x=(l^orv)&nk; known=nk
        mask=(1<<W)-1; x&=mask; known&=mask
    return out
nodes=0
def member(v):
    global nodes
    n=len(v); tgt=[int(c) for c in v]
    def rec(val,m):
        global nodes
        nodes+=1
        tr=trace(val,m,n)
        for s,x in enumerate(tr):
            if x is None: break
            if x!=tgt[s]: return None
        else:
            if len(tr)==n: return (val,m)
        for b in (0,1):
            r=rec(val|(b<<m),m+1)
            if r is not None: return r
        return None
    return rec(0,0)
if __name__=="__main__":
    for v in sys.argv[1:]:
        nodes=0; r=member(v)
        print(v, "IN X_R, witness prefix (cell1 first): "+format(r[0],"0%db"%r[1])[::-1] if r else "NOT in X_R", "nodes",nodes)
