import itertools
# Rule 90: centre column of a finite seed on [-3,3]; claim: eventually periodic iff p_k = p_-k for k>=1 (then column = p0,0,0,...)
T=260; bad=0; n=0
for bits in itertools.product([0,1],repeat=7):
    W=2*T+20; x=[0]*W; c=W//2
    for k,b in zip(range(-3,4),bits): x[c+k]=b
    col=[]
    for t in range(T):
        col.append(x[c]); x=[x[i-1]^x[(i+1)%W] for i in range(W)]
    sym=all(bits[3+k]==bits[3-k] for k in (1,2,3))
    # eventually periodic test: some period p<=40 on t in [60,T)
    per=any(all(col[t]==col[t+p] for t in range(60,T-p)) for p in range(1,41))
    n+=1
    if per!=sym: bad+=1
    if sym and any(col[1:]): bad+=1
print("rule 90 seeds on [-3,3]:",n,"violations of (ev. periodic <=> symmetric, then zero after t=0):",bad)
