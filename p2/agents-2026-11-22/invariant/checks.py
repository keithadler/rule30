import numpy as np, random
from lam import rows_from_e
e,L=rows_from_e(16)
print("all no-11 words of length 16:",len(e))
print("x(-7,0) == 1+e(2)+e(3):", bool(((L[:,6]^1^e[:,2]^e[:,3])==0).all()))
print("x(-12,0)=1 => x(-14,0)=1:", bool((L[L[:,11]==1][:,13]==1).all()))
print("x(-12,0)=1 => x(-13,0)=1 (all no-11 words):", bool((L[L[:,11]==1][:,12]==1).all()))
print("(x11,x12,x13)!=(0,1,0):", not bool(((L[:,10]==0)&(L[:,11]==1)&(L[:,12]==0)).any()))
# omega identity on random finite rows: sum w^i x'_i = sum w^i x_i x_{i+1} in GF(4); components via residues
random.seed(3); ok=True
for _ in range(2000):
    n=random.randint(1,40); x=[0,0,0]+[random.getrandbits(1) for _ in range(n)]+[0,0,0]
    y=[ (x[i-1] if i>0 else 0)^(x[i]|(x[i+1] if i+1<len(x) else 0)) for i in range(len(x))]
    for res in (0,1,2):   # GF(2) components: sum over i not congruent to res
        a=sum(y[i] for i in range(len(x)) if i%3!=res)&1
        b=sum(x[i]&x[i+1] for i in range(len(x)-1) if i%3!=res)&1
        ok&=(a==b)
print("omega identity (three residue forms) on 2000 random finite rows:",ok)
