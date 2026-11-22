import pickle,sys,itertools
from scc import sccs
k=int(sys.argv[1]); size=int(sys.argv[2]); mt,s0=pickle.load(open(f"min{k}.pkl","rb"))
comps=[c for c in sccs(mt) if len(c)==size]
c=comps[0]; cs=set(c)
def ok(gw):
    S=set(c)
    for g in gw:
        for ch in "0"*(g-1)+"1":
            S={mt[v][int(ch)] for v in S if mt[v][int(ch)] in cs}
            if not S: return False
    return True
# start after a 1
alph=[2,3,4,5]
allowed={():True}; forb=[]
cur=[()]
for L in range(1,13):
    nxt=[]
    for w in cur:
        for g in alph:
            x=w+(g,)
            if not ok((5,)*0+x):  # as factor: need to be readable from some state after a 1; approximate by any state
                # minimal?
                if ok(x[1:]) and ok(x[:-1]): forb.append(x)
            else: nxt.append(x)
    cur=nxt
    print(L,len(cur))
print("minimal forbidden gap words:",forb)
