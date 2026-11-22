import sys
def run(Lstr,Rbits,ph,T,show=True):
    # Lstr: L(1).. ; Rbits int bit i-1 = cell i. Require center c(t)=(t+ph)&1
    cells=set()
    for k,ch in enumerate(Lstr):
        if ch=='1': cells.add(-(k+1))
    i=1
    while Rbits:
        if Rbits&1: cells.add(i)
        Rbits>>=1; i+=1
    if ph: cells.add(0)
    e=[];fail=None
    for t in range(T):
        c=1 if 0 in cells else 0
        if c!=((t+ph)&1) and fail is None: fail=t
        if show: print(f"{t:3d} "+''.join('#' if j in cells else ('|' if j==0 else '.') for j in range(-len(Lstr)-T,30)))
        if (t+ph)%2==0: e.append(1 if 1 in cells else 0)
        lo=min(cells)-1; hi=max(cells)+1
        cells={j for j in range(lo,hi+1) if ((j-1) in cells) ^ ((j in cells) or ((j+1) in cells))}
    return fail,e
if __name__=="__main__":
    f,e=run(sys.argv[1],int(sys.argv[2],2),int(sys.argv[3]),int(sys.argv[4]))
    print("fail at",f,"e=",''.join(map(str,e)))
