import random, itertools
random.seed(1)
# ---------- (i) product CA: F(a,b) = (R150(b), R150(a)); symmetric seed => column alternates (1,0),(0,1)
def r150(x): n=len(x); return [x[(i-1)%n]^x[i]^x[(i+1)%n] for i in range(n)]
ok=True
for trial in range(20):
    W=400; half=[random.randint(0,1) for _ in range(6)]
    a=[0]*W; c=W//2; a[c]=1
    for k,v in enumerate(half,1): a[c+k]=v; a[c-k]=v
    b=[0]*W
    for t in range(150):
        want=(1,0) if t%2==0 else (0,1)
        if (a[c],b[c])!=want: ok=False
        a,b=r150(b),r150(a)
print("(i) swap-product of rule 150, symmetric seeds: column alternates (1,0),(0,1):",ok)

# ---------- forced left half from e (sideways), phase 0: col0(t)=t%2
def forced_left(e, K):
    # e: list of bits length m ; returns time-0 row depths 1..K (needs K <= 2m-2 or so)
    T=2*len(e)
    c0=[t%2 for t in range(T)]
    c1=[(1-e[t//2]) if t%2==0 else 1 for t in range(T)]
    prev,cur=c0,c1; row=[cur[0]]
    for k in range(1,K):
        n=len(cur)-1
        nxt=[cur[t+1]^(cur[t]|prev[t]) for t in range(n)]
        prev,cur=cur[:n],nxt
        if not cur: break
        row.append(cur[0])
    return row
def check_forward(L, e, steps):
    # simulate left half with boundary; return True if col -1 matches (not e, 1)
    x=list(L)+[0]*(steps+5)   # x[k-1] = depth k
    for t in range(steps):
        want = (1-e[t//2]) if t%2==0 else 1
        if x[0]!=want: return False
        c=t%2
        y=[0]*len(x)
        for k in range(len(x)-1):
            l=x[k+1]; ce=x[k]; r=(x[k-1] if k>0 else c)
            y[k]=l^(ce|r)
        x=y
    return True
e=[random.randint(0,1) for _ in range(60)]
L=forced_left(e,100)
print("forced_left consistent with forward simulation (first 40 steps):",check_forward(L[:100],e,40))

# ---------- (iv) e eventually periodic => L(e) eventually spatially periodic
def find_period(row, maxp=2000):
    n=len(row)
    for p in range(1,maxp):
        # periodic on the last 60% of the row
        s=n*2//5
        if all(row[i]==row[i+p] for i in range(s,n-p)): return p
    return None
for name,pre,per in [("gap5",[],[1,0,0,0,0]),("gap2",[],[1,0]),("gap3",[],[1,0,0]),("gaps 2,5",[],[1,0,1,0,0,0,0]),
                     ("pre+gap5",[0,1,0,0,1,0,1],[1,0,0,0,0]),("gap 3,5,5,5",[],[1,0,0]+[1,0,0,0,0]*3),("gap4",[1,1,0],[1,0,0,0])]:
    m=2600; e=(pre+per*m)[:m]
    row=forced_left(e,1800)
    print("(iv)",name,"spatial period of forced left half:",find_period(row), " longest zero run:",max(len(s) for s in ''.join(map(str,row)).split('1')))

# ---------- (ii) recurrent right windows: count distinct windows [1,j] at even times late in runs
def right_windows(R, steps, burn, J):
    x=list(R)+[0]*(steps+3)
    seen=[set() for _ in range(J+1)]
    for t in range(steps):
        if t%2==0 and t>=burn:
            for j in range(1,J+1): seen[j].add(tuple(x[:j]))
        c=t%2; y=[0]*len(x)
        for i in range(len(x)-1):
            l=(x[i-1] if i>0 else c); y[i]=l^(x[i]|x[i+1])
        x=y
    return [len(seen[j]) for j in range(1,J+1)]
for R in ([], [1], [random.randint(0,1) for _ in range(30)]):
    cnt=right_windows(R,3000,1500,14)
    print("(ii) distinct windows [1,j] at even times, t in [1500,3000):",cnt, " bound ceil(j/2)+1:",[ (j+1)//2+1 for j in range(1,15)])
