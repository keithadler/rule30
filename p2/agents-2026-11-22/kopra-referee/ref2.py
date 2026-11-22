from math import comb
N=200
f=[0]*N; e=2
while e-1<N: f[e-1]=1; e*=2
def mul(a,b):
    c=[0]*N
    for i in range(N):
        if a[i]:
            for j in range(N-i): c[i+j]^=b[j]
    return c
fk=[1]+[0]*(N-1)
for k in range(1,10):
    fk=mul(fk,f)
    col=[(comb(t,(t+k)//2)&1) if (t+k)%2==0 and t>=k else 0 for t in range(N)]
    print(k, col==fk, [i for i in range(40) if fk[i]], [i for i in range(40) if col[i]])
