import pickle,sys
k=int(sys.argv[1]); mt,s0=pickle.load(open(f"min{k}.pkl","rb"))
def gaps2word(g): return "".join("1"+"0"*(x-1) for x in g)
def inlang(word,reps=400):
    # exists state from which word^reps is readable?
    cur=set(range(len(mt)))
    for r in range(reps):
        for ch in word:
            cur={mt[v][int(ch)] for v in cur if mt[v][int(ch)]>=0}
            if not cur: return False
    return True
import itertools
res=[]
for L in range(1,7):
    for g in itertools.product((2,3,4,5),repeat=L):
        # primitive, canonical rotation
        if any(g[i:]+g[:i]<g for i in range(L)): continue
        if any(L%d==0 and g==g[:d]*(L//d) for d in range(1,L)): continue
        if inlang(gaps2word(g)): res.append(g)
print(k,res)
