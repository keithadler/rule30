# Adversarial window test. Window = columns 1..m (bit k-1 = column k). Column 0 = t mod 2.
# Column m+1 is arbitrary (adversary) at every step. Reachable set of (t mod 2, window) from a start word.
# If column 1 at even times alternates on the whole reachable set, then EVERY right half with that
# prefix has e = alternating forever (a wall).
import sys
def step(R,b,inp,m):
    full = R | (inp<<m)
    return (((R<<1)|b) ^ (R | (full>>1))) & ((1<<m)-1)
def reach(start,m,phase=0):
    seen={(phase,start)}; fr=[(phase,start)]
    while fr:
        nf=[]
        for (p,R) in fr:
            for inp in (0,1):
                s=(p^1, step(R,p,inp,m))
                if s not in seen: seen.add(s); nf.append(s)
        fr=nf
    return seen
def analyse(start,m):
    S=reach(start,m)
    # which columns are 'determined': project reachable set on cols 1..k, see if deterministic cycle
    res={}
    for k in range(1,m+1):
        proj={(p,R&((1<<k)-1)) for p,R in S}
        res[k]=len(proj)
    return S,res
if __name__=="__main__":
    m=int(sys.argv[1]); start=int(sys.argv[2],2) if len(sys.argv)>2 else None
    # start word: columns 1..m of seed "single one at cell 6"
    w=sys.argv[2] if len(sys.argv)>2 else '000001'
    w=(w+'0'*m)[:m]
    start=sum(1<<i for i,c in enumerate(w) if c=='1')
    S,res=analyse(start,m)
    print('reachable',len(S)); print(res)
