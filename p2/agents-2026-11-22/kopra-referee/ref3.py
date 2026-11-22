import random
random.seed(77)
# forced left half, own implementation, phase 0: col0(t)=t%2; col-1(t)= 1-e[t/2] (t even), 1 (t odd)
# leftward: x(i-1,t) = x(i,t+1) ^ (x(i,t) | x(i+1,t))
def forced(e,K):
    T=2*len(e)
    A=[t%2 for t in range(T)]            # column i+1
    B=[(1-e[t//2]) if t%2==0 else 1 for t in range(T)]  # column i
    row=[B[0]]
    for k in range(2,K+1):
        C=[B[t+1]^(B[t]|A[t]) for t in range(len(B)-1)]
        A,B=B[:len(C)],C
        row.append(B[0])
    return row   # depths 1..K
# S4c: compare L(0e) and L(1e)
agree3={0:0,1:0}; tot={0:0,1:0}; firstdiff={}
for tr in range(400):
    e=[random.randint(0,1) for _ in range(140)]
    A=forced([0]+e,200); B=forced([1]+e,200)
    d=[k+1 for k in range(200) if A[k]!=B[k]]
    tot[e[0]]+=1
    if max(d)<=2: agree3[e[0]]+=1
    firstdiff.setdefault(e[0],[]).append(max(d))
print("S4c: by e(0): cases",tot,"with L(0e),L(1e) differing ONLY at depths 1,2:",agree3)
print("  e(0)=1: max differing depth distribution (min,median,max):",sorted(firstdiff[1])[0],sorted(firstdiff[1])[len(firstdiff[1])//2],sorted(firstdiff[1])[-1])
# also verify A,B both evolve (boundary-driven) into same row at time 1
def step_left(row,c0):  # row[k-1]=depth k ; needs depth k+1
    return [row[k+1]^(row[k]|(row[k-1] if k>0 else c0)) for k in range(len(row)-1)]
e=[0]+[random.randint(0,1) for _ in range(100)]
A=forced([0]+e,150); B=forced([1]+e,150)
print("  example e(0)=0: A[:6],B[:6]",A[:6],B[:6],"time-1 rows equal:",step_left(A,0)==step_left(B,0))
# S4a: spatial periods
def period(row,maxp):
    n=len(row); s=n//3
    for p in range(1,maxp):
        if all(row[i]==row[i+p] for i in range(s,n-p)): return p
for name,pre,per in [("gap2",[],[1,0]),("gap3",[],[1,0,0]),("gap5",[],[1,0,0,0,0]),("2,5",[],[1,0,1,0,0,0,0]),("3,5,5,5",[],[1,0,0]+[1,0,0,0,0]*3),("pre+5",[0,1,0,0,1,0,1],[1,0,0,0,0]),
   ("gap1",[],[1]),("gap0",[],[0]),("gap4",[],[1,0,0,0]),("gap6",[],[1,0,0,0,0,0]),("rand7",[1,1,0],[1,1,0,1,0,0,0])]:
    m=2400; e=(pre+per*m)[:m]
    row=forced(e,2400)
    print("S4a",name,period(row,1500))
