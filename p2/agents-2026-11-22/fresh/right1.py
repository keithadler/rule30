import sys
# right half: bit k-1 = column k (k>=1). column 0 forced t mod 2.
def step(R,b):
    # x'(k) = x(k-1) xor (x(k) or x(k+1))
    return ((R<<1)|b) ^ (R | (R>>1))
def run(R,T,show=0):
    e=[]
    for t in range(T):
        if t%2==0: e.append(R&1)
        if t<show: print(t%2, ''.join(str((R>>k)&1) for k in range(60)))
        R=step(R,t&1)
    return e
R=1<<5
e=run(R,60,60)
for w in range(1,9):
  for R in range(1<<(w-1),1<<w):
    e=run(R,20000)
    s=''.join(map(str,e))
    tail=s[-400:]
    if '00' not in tail and '11' not in tail:
        # when does it start
        i=len(s)
        while i>=2 and s[i-2:i] in('10','01') : i-=1
        print(w,bin(R)[2:][::-1],'alternating from',i)
