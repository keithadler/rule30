# Autonomy lemma check. Left half-line, cells -1,-2,... stored as x[d-1].
# driven(c): boundary cell 0 = c(t).  Claim: if x_t(-1)=1 at all odd t<T (boundary alternating),
# the orbit equals the orbit with boundary 0, with boundary = column -1 (mirror), and with any c* having c*(2s)=0 whenever x_2s(-1)=0.
import random
def step(x,c):
    W=len(x); n=[0]*W
    for d in range(1,W):
        right = x[d-2] if d>=2 else c
        n[d-1]= x[d] ^ (x[d-1] | right)
    return n   # last cell junk; we only compare inside the light cone
def forced_left(e):
    m=len(e); L=[]
    for d in range(1,2*m+1):
        for bit in (0,1):
            x=L+[bit]+[0]*(2*m+5)   # padding irrelevant for time d-1 at cell -1
            for t in range(d-1): x=step(x,t&1)
            want = (1-e[(d-1)//2]) if (d-1)%2==0 else 1
            if x[0]==want: L.append(bit); break
        else: raise Exception
    return L
random.seed(1); bad=0; tot=0
for trial in range(200):
    m=random.randint(5,28)
    e=[random.randint(0,1) for _ in range(m)]
    if trial%2:   # no-11 version
        for i in range(1,m):
            if e[i-1]: e[i]=0
    L=forced_left(e); T=2*m
    xs=[L+[0]*(T+3) for _ in range(4)]
    for t in range(T):
        b=xs[0][0]
        assert b==(1 if t&1 else 1-e[t//2])
        cs=[t&1, 0, xs[2][0], (0 if (t%2==0 and b==0) else random.randint(0,1))]
        xs=[step(x,c) for x,c in zip(xs,cs)]
        # compare inside light cone: cells depth <= len-1-(t+1)
        lim=len(L)+T+3-(t+2)
        tot+=1
        if not all(x[:lim]==xs[0][:lim] for x in xs): bad+=1
print("comparisons",tot,"mismatches",bad)
