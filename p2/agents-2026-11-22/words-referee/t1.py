import sys; sys.path.insert(0,sys.argv[1])
from ref import *
random.seed(12345)
# --- autonomy: full two-sided sim with forced... instead: test lemma directly on left half-line with boundary sequences.
# Left half: cells -1..-N as bits (bit j = cell -(j+1)). x'(i)=x(i-1) xor (x(i) or x(i+1)); for left cells, left nbr = higher bit.
def lstep(L,c0):  # exact on infinite left half (python ints, finite support growing left)
    return (L>>1) ^ (L | ((L<<1)|c0))
# NB: x(i-1) is the cell further left = higher bit => L>>1 ; x(i+1) = lower bit => L<<1 | c0
# Build left halves compatible with alternation: random L, evolve with alternating c0, record whether col -1 is 1 at odd times.
# Lemma says: as long as hypotheses hold (col0=0 at even, col-1=1 at odd), zero-boundary orbit equals true orbit.
mis=0; tested=0; longest=0
for trial in range(200000):
    N=random.randint(1,40); L=random.getrandbits(N)
    A=L;B=L;C=L;t=0
    while True:
        if t%2==1 and not (A&1): break
        A2=lstep(A,t%2); B2=lstep(B,0); C2=lstep(C,C&1)
        # random admissible: at even times 0 if x(-1)=0 else random; odd: random
        A=A2
        if (B2!=A2) or (C2!=A2): mis+=1
        B=B2;C=C2;t+=1;tested+=1
    longest=max(longest,t)
print("autonomy: steps compared",tested,"mismatches",mis,"longest survival",longest)
# brute force: zero-boundary half-line, finite rows width<=22: max time col -1 is 1 at all odd times
best=0
for N in range(1,19):
    for L in range(1<<(N-1),1<<N):
        X=L;t=0
        while not (t%2==1 and not (X&1)):
            X=lstep(X,0);t+=1
            if t>500: print("SURVIVOR",N,L);break
        best=max(best,t)
    print(N,best,flush=True) if N%6==0 else None
