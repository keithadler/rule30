# One-sided question: finite left row l (bit k-1 = column -k), column 0 forced 0,1,0,1...
# admissible iff column -1 is 1 at every odd time. How long can a finite l survive?
import numpy as np, sys
W=int(sys.argv[1])
L=np.arange(1,1<<W,dtype=object)  # python ints
best={}
import itertools
def surv(l,T=4000):
    t=0
    while t<T:
        b=t&1
        if b==1 and not (l&1): return t
        l=(l>>1)^(l|(l<<1)|b)
        t+=1
    return T
res=[]
for l in range(0,1<<W):
    s=surv(l,400)
    res.append((s,l))
res.sort(reverse=True)
for s,l in res[:12]: print(s,bin(l)[2:][::-1], l.bit_length())
# per width best
bw={}
for s,l in res:
    w=l.bit_length()
    if w not in bw: bw[w]=(s,l)
for w in sorted(bw): print(w,bw[w][0],bin(bw[w][1])[2:][::-1])
