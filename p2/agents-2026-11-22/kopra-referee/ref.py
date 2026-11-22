import random
random.seed(20261121)
# ---- S1: product CA on Z (dict-free: big arrays, no wrap reaching centre)
def r150(x):
    n=len(x); return [ (x[i-1] if i>0 else 0)^x[i]^(x[i+1] if i<n-1 else 0) for i in range(n)]
bad=0
for tr in range(200):
    T=120; h=random.randint(0,15); W=2*(T+h)+11; c=W//2
    a=[0]*W; a[c]=1
    for k in range(1,h+1):
        v=random.randint(0,1); a[c+k]=v; a[c-k]=v
    b=[0]*W
    la=min(i for i in range(W) if a[i])
    for t in range(T):
        if (a[c],b[c])!=((1,0) if t%2==0 else (0,1)): bad+=1
        L=min(i for i in range(W) if a[i] or b[i])
        if L!=la-t: bad+=1   # left edge speed exactly 1
        a,b=r150(b),r150(a)
print("S1 violations:",bad)
# left permutivity of F exhaustively
ok=True
for rest in range(16):
    outs=set()
    for la_ in (0,1):
        for lb in (0,1):
            a1,b1,a2,b2=[(rest>>k)&1 for k in range(4)]
            outs.add((lb^b1^b2, la_^a1^a2))
    ok&=len(outs)==4
print("S1 left permutive:",ok)
# ---- S2: rule 90 random seeds, big-int
def r90col(bits,T):
    # bits dict pos->bit ; use python int with offset
    off=T+40; x=0
    for k,v in bits.items():
        if v: x|=1<<(off+k)
    col=[]
    for t in range(T):
        col.append((x>>off)&1); x=(x<<1)^(x>>1)
    return col
bad=0;n=0
for tr in range(3000):
    R=random.randint(1,12)
    bits={k:random.randint(0,1) for k in range(-R,R+1)}
    if tr%3==0:
        for k in range(1,R+1): bits[-k]=bits[k]
    if tr%3==1:  # nearly symmetric: one asymmetric pair
        for k in range(1,R+1): bits[-k]=bits[k]
        k=random.randint(1,R); bits[k]^=1
    sym=all(bits[k]==bits[-k] for k in range(1,R+1))
    T=1100; col=r90col(bits,T)
    per=any(all(col[t]==col[t+p] for t in range(500,T-p)) for p in range(1,129))
    n+=1
    if per!=sym: bad+=1; print("S2 counter",bits)
    if sym and any(col[1:]): bad+=1
print("S2 seeds",n,"violations",bad)
# f^k identity: column from single 1 at position k equals coefficients of f^k
def polymul(a,b,N):
    c=[0]*N
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if i+j>=N: break
                c[i+j]^=y
    return c
N=300; f=[0]*N; e=1
while e-1<N: f[e-1]=1; e*=2
fk=[1]+[0]*(N-1); okf=True
for k in range(1,9):
    fk=polymul(fk,f,N)
    okf&= r90col({k:1},N)==fk and r90col({-k:1},N)==fk
print("S2 f^k identity:",okf)
