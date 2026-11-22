import pickle,sys,itertools
from scc import sccs
k=int(sys.argv[1]); mt,s0=pickle.load(open(f"min{k}.pkl","rb"))
comps=[c for c in sccs(mt) if len(c)>1 or c[0] in mt[c[0]]]
for c in comps:
    cs=set(c)
    # gap words inside SCC: start at states after reading a '1' inside the scc
    def words(maxg):
        res={}
        start={mt[v][1] for v in c if mt[v][1] in cs}
        # read gap g = '0'*(g-1)+'1' staying in cs
        def rd(S,g):
            w="0"*(g-1)+"1"
            for ch in w:
                S={mt[v][int(ch)] for v in S if mt[v][int(ch)] in cs}
                if not S: return S
            return S
        level={():start}
        out=[]
        for L in range(1,maxg+1):
            nl={}
            for gw,S in level.items():
                for g in range(1,8):
                    T=rd(S,g)
                    if T: nl[gw+(g,)]=T
            level=nl; out.append(len(nl))
            if L==1: print("   gaps",sorted(g[0] for g in nl))
            if L==2: print("   pairs",sorted(nl))
            if L==3 and len(nl)<60: print("   triples",sorted(nl))
        return out
    print(" scc size",len(c)); print("   gapword counts",words(14))
