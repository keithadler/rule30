# independent kernel computation from random finite rows (kernel here >= true solution space >= trivial span)
import sys, random, numpy as np
random.seed(77)
def step(x): return (x<<1)^(x|(x>>1))
def rank_modp(M,p):
    M=M.copy()%p; r=0
    for c in range(M.shape[1]):
        nz=np.nonzero(M[r:,c])[0]
        if not len(nz): continue
        i=r+nz[0]; M[[r,i]]=M[[i,r]]; M[r]=(M[r]*pow(int(M[r,c]),-1,p))%p
        mk=M[:,c]!=0; mk[r]=False; M[mk]=(M[mk]-np.outer(M[mk,c],M[r]))%p
        r+=1
        if r==M.shape[0]: break
    return r
def run(k,m,p,q,nrows):
    K=(1<<k)-1; mask=K
    comp={0:(1,0),1:(0,1),2:(1,1)}
    rows=[]
    for _ in range(nrows):
        n=random.randint(1,26); x=(random.getrandbits(n)|1)<<(k+3*random.randint(1,3)+random.randint(0,2))
        if q==1:
            f=np.zeros((m+1)*K,dtype=np.int64)
            for j in range(m+1):
                y=x; i=0
                while y:
                    v=y&mask
                    if v: f[j*K+v-1]+=1
                    y>>=1
                # windows hanging off the low end: shift left by k first
                x=step(x)
            rows.append(f%p)
        else:
            c=np.zeros(((m+1)*K,2),dtype=np.int64)
            for j in range(m+1):
                y=x; i=0
                while y:
                    v=y&mask
                    if v: c[j*K+v-1]^=comp[i%3]
                    y>>=1; i+=1
                x=step(x)
            # two GF(2) equations over unknown bits (a,b) per column: (c0a+c1b), (c0b+c1a+c1b)
            e1=np.zeros(2*(m+1)*K,dtype=np.int64); e2=e1.copy()
            e1[0::2]=c[:,0]; e1[1::2]=c[:,1]; e2[0::2]=c[:,1]; e2[1::2]=c[:,0]^c[:,1]
            rows+= [e1,e2]
    A=np.unique(np.array(rows),axis=0); r=rank_modp(A,p)
    triv=(m+1)*(2**(k-1)-1)+m*2**(k-3)
    if q==3: triv*=2
    print(f"k={k} m={m} p={p} twist={q}: unknowns {A.shape[1]} kernel<= {A.shape[1]-r}  trivial-dim formula {triv}",flush=True)
for a in [(8,3,2,1)]:
    run(*a, 4000 if a[0]<7 else 6000)
