def forced(e,K):
    T=2*len(e); A=0;B=0
    for t in range(T):
        if t%2: A|=1<<t; B|=1<<t
        elif not e[t//2]: B|=1<<t
    row=[B&1]
    for k in range(2,K+1):
        C=(B>>1)^(B|A); A,B=B,C; row.append(B&1)
    return row
def period(row,s,maxp):
    n=len(row)
    for p in range(1,maxp):
        if n-p-s<max(2*p,500): return None
        if all(row[i]==row[i+p] for i in range(s,n-p)): return p
per=[1,0,0]+[1,0,0,0,0]*3
K=60000; m=K+2000
row=forced((per*m)[:m],K)
print("3,5,5,5 K=60000: period (tail from 20000, p<13000):",period(row,20000,13000))
print("researcher artifact check: 1800-1800*2//5 =",1800-1800*2//5)
print("is row 1080-periodic on [300,1800)?",all(row[i]==row[i+1080] for i in range(300,720)), sum(row[i]!=row[i+1080] for i in range(300,3000)))
