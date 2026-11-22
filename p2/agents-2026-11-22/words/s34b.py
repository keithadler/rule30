import pickle,sys,itertools,random
from scc import sccs
k=int(sys.argv[1]); mt,s0=pickle.load(open(f"min{k}.pkl","rb"))
c=[c for c in sccs(mt) if len(c)==34][0]; cs=set(c)
# S34 as a set of bi-infinite sequences: words readable inside the SCC. Minimal forbidden binary factors up to length 40:
def readable(w):
    S=cs
    for ch in w:
        S={mt[v][int(ch)] for v in S if mt[v][int(ch)] in cs}
        if not S: return False
    return True
forb=[]; cur=[""]
for L in range(1,44):
    nxt=[]
    for w in cur:
        for a in "01":
            x=w+a
            if readable(x): nxt.append(x)
            elif readable(x[1:]): forb.append(x)
    cur=nxt
def g(w): 
    return w
print("minimal forbidden factors of S34 (binary):",forb)
print("word counts n=1..43 last:",len(cur))
# check: S34 == binary sequences avoiding forb (compare counts with a direct enumeration to length 30)
def avoid(n):
    cur=[""]
    for L in range(n):
        cur=[w+a for w in cur for a in "01" if not any((w+a).endswith(f) for f in forb)]
    return len(cur)
cnt=[""]
cc=[""]; ok=True
for L in range(1,31):
    cc=[w+a for w in cc for a in "01" if readable(w+a)]
    if len(cc)!=avoid(L): ok=False
print("S34 equals the SFT with those forbidden words up to length 30:",ok)
pickle.dump(forb,open("s34_forb.pkl","wb"))
