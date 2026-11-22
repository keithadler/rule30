# real finite seeds: find ones with alternating center for many steps, check col -7 relation and GF4 identity
import random
random.seed(20261121)
def step(x): # x int, bit i = cell at position i-OFF ; left neighbor = lower position
    return (x<<1) ^ (x | (x>>1))   # x'(i)=x(i-1)^(x(i)|x(i+1)); x(i-1) at bit i is x<<1
OFF=400
def cell(x,i): return (x>>(i+OFF))&1
best=0;tested=0;viol=0
for trial in range(400000):
    w=random.randint(8,20)
    x=0
    for i in range(-w,w+1):
        if random.getrandbits(1): x|=1<<(i+OFF)
    x&=~(1<<OFF)
    rows=[x];t=0
    while cell(rows[-1],0)==t%2 and t<60:
        rows.append(step(rows[-1]));t+=1
    # rows[0..t-1] have center alternating; t = first failure time
    if t<16: continue
    # e(s)=x(1,2s); relation x(-7,2s)=1+e(s+2)+e(s+3) should hold when dependency inside valid window: needs col0 up to time 2s+7
    for s in range(0,(t-8)//2):
        tested+=1
        if cell(rows[2*s],-7)!=1^cell(rows[2*s+4],1)^cell(rows[2*s+6],1): viol+=1
    best=max(best,t)
print("col -7 tests",tested,"violations",viol,"longest alternation",best)
# GF4 identity incl. half-line
v=0
for _ in range(20000):
    n=random.randint(1,60); x=random.getrandbits(n)<<(OFF-random.randint(0,n)); y=step(x)
    for r in range(3):
        a=sum(cell(y,i) for i in range(-200,200) if i%3!=r)&1
        b=sum(cell(x,i)&cell(x,i+1) for i in range(-200,200) if i%3!=r)&1
        v+=a!=b
    # half-line: components of omega^i: (1, w): i%3==0 ->(1,0); 1->(0,1); 2->(1,1)
    comp={0:(1,0),1:(0,1),2:(1,1)}
    L=[0,0];R=[0,0]
    for i in range(-200,0):
        for c in range(2):
            L[c]^=comp[i%3][c]&cell(y,i); R[c]^=comp[i%3][c]&cell(x,i)&cell(x,i+1)
    R[0]^=cell(x,-1)^cell(x,0); R[1]^=cell(x,0)   # x_-1 + w^2 x_0, w^2=(1,1)
    v+=L!=R
print("GF4 violations",v)
