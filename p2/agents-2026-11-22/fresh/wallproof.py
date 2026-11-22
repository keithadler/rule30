# For a window word u (columns 1..m at an even time), decide by exhaustive search whether e is the SAME
# for every behaviour of column m+1 (a blocking word). Prints the forced e and its eventual period.
import sys, random
from wall import reach
def stp(R,b,inp,m):
    full = R | (inp<<m)
    return (((R<<1)|b) ^ (R | (full>>1))) & ((1<<m)-1)
def step(R,b): return ((R<<1)|b) ^ (R | (R>>1))
def forced_e(u):
    m=len(u); start=sum(1<<i for i,c in enumerate(u) if c=='1')
    S=reach(start,m,0)
    cur=frozenset([start]); seen={}; e=[]
    while cur not in seen:
        seen[cur]=len(e)
        bits={R&1 for R in cur}
        if len(bits)>1: return None,len(S)
        e.append(bits.pop())
        nxt=set()
        for R in cur:
            for a in (0,1):
                R1=stp(R,0,a,m)
                for b in (0,1): nxt.add(stp(R1,1,b,m))
        cur=frozenset(nxt)
    pre=seen[cur]; per=len(e)-pre
    return (''.join(map(str,e[:pre])),''.join(map(str,e[pre:]))),len(S)
def state(w,t0,m):
    R=sum(1<<i for i,c in enumerate(w) if c=='1')
    for t in range(t0): R=step(R,t&1)
    return ''.join(str((R>>k)&1) for k in range(m))
cases=[('000001',4096,20),('11011001',8192,34),('10011001001',8192,30),('10011001001',8192,34)]
for w,t0,m in cases:
    u=state(w,t0,m)
    r,n=forced_e(u)
    print('seed right half',w,'time',t0,'window',u,'closure',n)
    print('   forced e = (preperiod, period):',r)
    if r:
        # simulation cross-check with random continuations
        bad=0
        for trial in range(200):
            ext=''.join(random.choice('01') for _ in range(random.randint(0,50)))
            R=sum(1<<i for i,c in enumerate(u+ext) if c=='1'); e=''
            for t in range(4000):
                if t%2==0: e+=str(R&1)
                R=step(R,t&1)
            pre,per=r
            want=(pre+per*(2000//len(per)+2))[:2000]
            if e!=want: bad+=1
        print('   random-continuation mismatches (200 runs x 2000 double steps):',bad)
