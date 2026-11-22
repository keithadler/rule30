# e for a finite right half R (int, bit i-1 = cell i), N double steps; then the least w for which
# the repetition lemma's conclusion 2*LCE(i,i2) < w + 2*i2 holds for all i<i2 within the computed prefix.
import sys
def evec(R,N):
    x=R; out=[]
    for s in range(N):
        out.append(x&1)
        for c in (0,1):
            x=((x<<1)|c) ^ (x | (x>>1))
    return out
def need(e,cut):
    # max over i<i2 of 2*LCE(i,i2)-2*i2+1 ; LCE truncated at the end of data (only pairs with LCE certain: stops before end)
    N=len(e); s="".join(map(str,e)); best=-10**9; arg=None
    K=64
    seen={}
    late=0
    for i2 in range(N-K):
        g=s[i2:i2+K]
        if g in seen:
            for i in seen[g]:
                l=K
                while i2+l<N and s[i+l]==s[i2+l]: l+=1
                if i2+l>=N: continue
                v=2*l-2*i2+1
                if v>best: best=v; arg=(i,i2,l)
                if i2>cut: late=max(late,l)
            seen[g].append(i2)
        else: seen[g]=[i2]
    # short repeats (<K) matter only if 2K-2*i2+1 > best, i.e. i2 small: brute force i2<K+200
    for i2 in range(1,min(N,K+200)):
        for i in range(i2):
            l=0
            while i2+l<N and s[i+l]==s[i2+l]: l+=1
            v=2*l-2*i2+1
            if v>best: best=v; arg=(i,i2,l)
    return best,arg,late
if __name__=="__main__":
    N=int(sys.argv[1])
    for R in [0,1,2,5,0b1011,0b110101,12345]:
        e=evec(R,N)
        gaps=[]; last=None
        for i,v in enumerate(e):
            if v:
                if last is not None: gaps.append(i-last)
                last=i
        from collections import Counter
        tail=Counter(gaps[len(gaps)//2:])
        for n in (N//8,N//4,N//2,N):
            b,a,late=need(e[:n],n//2)
            print("R=%d n=%d least w=%d at (i,i2,LCE)=%s ; longest repeat of length>=64 starting after n/2: %d"%(R,n,b,a,late))
        print("   gap histogram second half:",dict(tail))
