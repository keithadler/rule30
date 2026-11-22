import numpy as np, random, sys
def sim_e(R, n):
    """R: int, bit j = cell j+1 at time 0. returns e[0..n) with col0 = t mod 2"""
    X=R; e=[]
    for s in range(n):
        e.append(X&1)
        X=(X<<1)^(X|(X>>1))          # c=0
        X=((X<<1)|1)^(X|(X>>1))      # c=1
    return e
def step2(w,k):
    """w: uint64 array of k-cell states; returns union over 4 unknowns of the state 2 steps later"""
    out=[]
    for ab in range(4):
        X=w|np.uint64(ab<<k)
        X1=((X<<np.uint64(1))^(X|(X>>np.uint64(1))))&np.uint64((1<<(k+1))-1)
        X2=(((X1<<np.uint64(1))|np.uint64(1))^(X1|(X1>>np.uint64(1))))&np.uint64((1<<k)-1)
        out.append(X2)
    return np.unique(np.concatenate(out))
def read(S,a,k):
    T=S[(S&np.uint64(1))==np.uint64(a)]
    if len(T)==0: return T
    return step2(T,k)
def after(word,k,S=None):
    if S is None: S=np.arange(1<<k,dtype=np.uint64)
    for ch in word:
        S=read(S,int(ch),k)
        if len(S)==0: return S
    return S
