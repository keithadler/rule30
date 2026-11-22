# Exact test: is the binary word v in X_R (some right row gives e[0..n) = v)?  BFS over row prefixes.
import numpy as np, sys
def eval_e(rows,ncell,s):
    # rows: int64 array, bit i-1 = cell i, ncell cells known. return x_{2s}(1); needs ncell >= 2s+1
    x=rows.copy()
    for t in range(2*s):
        x=((x<<1)|(t&1)) ^ (x | (x>>1))
        # cells beyond known shrink by one per step; garbage stays to the right of what we read
    return x&1
def member(v,limit=60_000_000,verbose=False):
    n=len(v)
    rows=np.array([0,1],dtype=np.int64); ncell=1
    rows=rows[eval_e(rows,1,0)==int(v[0])]
    for s in range(1,n):
        # extend by two cells
        ext=[]
        for add in range(4): ext.append(rows | (np.int64(add)<<np.int64(ncell)))
        rows=np.concatenate(ext); ncell+=2
        rows=rows[eval_e(rows,ncell,s)==int(v[s])]
        if verbose: print(s,len(rows),flush=True)
        if len(rows)==0: return False
        if len(rows)>limit: return None
    return True
if __name__=="__main__":
    for v in sys.argv[1:]:
        print(v,member(v,verbose=True))
