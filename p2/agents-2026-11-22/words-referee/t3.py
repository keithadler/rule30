import sys; sys.path.insert(0,sys.argv[1])
from ref import *
k=int(sys.argv[2]); u0="01010000100001001"
S0=after(u0,k); print("k",k,"|S(u0)|",len(S0))
ids={S0.tobytes():0}; sets=[S0]; trans=[]; i=0
while i<len(sets):
    row=[]
    for a in (0,1):
        T=read(sets[i],a,k)
        if len(T)==0: row.append(-1); continue
        key=T.tobytes()
        if key not in ids: ids[key]=len(sets); sets.append(T)
        row.append(ids[key])
    trans.append(row); i+=1
    if len(sets)>200000: print("too many"); sys.exit()
n=len(sets); print("subset states reachable from u0:",n)
# forbidden factors anywhere after u0
def gapsword(g): return '1'+''.join('0'*(x-1)+'1' for x in g)
forb=["11","101","00000","10001","1001001",gapsword([3,5,5,3]),gapsword([3,5,3,5,3,5,3])]
print(forb)
# for each forbidden word, check no state can read it
import functools
for f in forb:
    cur=set(range(n))
    for ch in f:
        cur={trans[q][int(ch)] for q in cur}-{-1}
    print(f, "readable from some state:", bool(cur))
# is the SFT language contained? compare counts of words of length L from state 0-reachable recurrent part vs SFT: skip; spectral radius
M=np.zeros((n,n))
for q in range(n):
    for a in (0,1):
        if trans[q][a]>=0: M[q,trans[q][a]]+=1
print("spectral radius of reachable sub-DFA:",max(abs(np.linalg.eigvals(M))) if n<3000 else "skip")
# dead ends?
print("dead states:",sum(1 for r in trans if r==[-1,-1]))
