import sys
sys.path.insert(0,'/Users/keith/Documents/GitHub/rule30/p2')
from megacheck import forced_left
N=120
def evolve(row_bits, T, W):
    # row dict; simulate rule 30 full, return center column and rows
    cells=set(row_bits); out=[]
    rows=[]
    for t in range(T):
        rows.append(cells); out.append(1 if 0 in cells else 0)
        lo=min(cells)-1 if cells else 0; hi=max(cells)+1 if cells else 0
        n=set()
        for i in range(lo,hi+1):
            if ((i-1) in cells) ^ ((i in cells) or ((i+1) in cells)): n.add(i)
        cells=n
    return out,rows
best={}
for R in range(1<<10):
    for ph in (0,1):
        L=forced_left(R,ph,N)
        ones=[0]+[k+1 for k in range(N) if L[k]]
        for a,b in zip(ones,ones[1:]):
            g=b-a
            if g>=12 and a<=60: print(f"R={R:010b} w={R.bit_length()} ph={ph} a={a} next={b} gap={g} L={''.join(map(str,L[:b+3]))}")
