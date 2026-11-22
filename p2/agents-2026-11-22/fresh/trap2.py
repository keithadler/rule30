import sys
from wall import reach
from collections import defaultdict
def step(R,b): return ((R<<1)|b) ^ (R | (R>>1))
def stp(R,b,inp,m):
    full = R | (inp<<m)
    return (((R<<1)|b) ^ (R | (full>>1))) & ((1<<m)-1)
def trap(m,t0,R0=0):
    R=R0
    for t in range(t0): R=step(R,t&1)
    start=R&((1<<m)-1)
    return start,reach(start,m,t0&1)
def elang(S,m,N,init=None):
    ev=[R for p,R in S if p==0]
    succ={}
    for R in ev:
        s=set()
        for a in (0,1):
            R1=stp(R,0,a,m)
            for b in (0,1): s.add(stp(R1,1,b,m))
        succ[R]=s
    cur={frozenset(ev if init is None else init):1}
    cnt=[]; 
    for n in range(N):
        nxt=defaultdict(int)
        for A,c in cur.items():
            for bit in (0,1):
                B=frozenset(x for R in A if (R&1)==bit for x in succ[R])
                if B: nxt[B]+=c
        cur=nxt; cnt.append(sum(cur.values()))
    return cnt,succ
if __name__=="__main__":
    m=int(sys.argv[1]); t0=int(sys.argv[2])
    start,S=trap(m,t0)
    cnt,succ=elang(S,m,60)
    print('trap size',len(S)); print('e-words by length:',cnt)
    print('ratios', [round(cnt[i+1]/cnt[i],3) for i in range(40,59)])
    # enumerate words of length 40 and gap statistics
    ev=[R for p,R in S if p==0]
    cur={'':frozenset(ev)}
    for n in range(36):
        nxt={}
        for w,A in cur.items():
            for bit in (0,1):
                B=frozenset(x for R in A if (R&1)==bit for x in succ[R])
                if B: nxt[w+str(bit)]=B
        cur=nxt
    gaps=defaultdict(int)
    import re
    for w in cur:
        ones=[i for i,c in enumerate(w) if c=='1']
        for a,b in zip(ones,ones[1:]): gaps[b-a]+=1
    print('gap histogram over all length-36 words:',dict(gaps))
    print('contains 11:',any('11' in w for w in cur),' max zero run:',max(len(z) for w in cur for z in w.split('1')))
