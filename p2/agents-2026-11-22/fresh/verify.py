# Independent check of the two finite-computation claims by direct simulation with random right continuations.
import random
def step(R,b): return ((R<<1)|b) ^ (R | (R>>1))
def e_of(R,T):
    e=[]
    for t in range(T):
        if t%2==0: e.append(R&1)
        R=step(R,t&1)
    return e
random.seed(1)
W='00000101000001011100'
bad=0
for trial in range(300):
    ext=''.join(random.choice('01') for _ in range(random.randint(0,60)))
    w=W+ext
    R=sum(1<<i for i,c in enumerate(w) if c=='1')
    e=e_of(R,6000)
    if any(e[i]==e[i+1] for i in range(len(e)-1)): bad+=1
print('wall word: violations of exact alternation of e in 300 random continuations x 3000 double steps:',bad)
U='000111101011111101'
blocks={'5','3555','353555','35353555'}
bad=0; hist={}
import re
for trial in range(300):
    ext=''.join(random.choice('01') for _ in range(random.randint(0,60)))
    w=U+ext
    R=sum(1<<i for i,c in enumerate(w) if c=='1')
    e=e_of(R,6000)
    ones=[i for i,x in enumerate(e) if x]
    g=''.join(str(b-a) for a,b in zip(ones,ones[1:]))
    if set(g)-set('35'): bad+=1; continue
    for k in re.findall(r'3(5*)(?=3)',g): hist[len(k)]=hist.get(len(k),0)+1
print('trap word: runs with a gap not in {3,5}:',bad)
print('number of 5s between consecutive 3s (histogram):',dict(sorted(hist.items())))
