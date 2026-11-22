import sys
def gaps(R,ph,T):
    row=R; last=None; out=[]
    for t in range(T):
        c=(t+ph)&1
        if c==0 and row&1:
            s=t//2
            if last is not None: out.append(s-last)
            last=s
        row=((row<<1)|c)^(row|(row>>1))
        row&=(1<<(T-t+2))-1
    return out
if __name__!="__main__": raise SystemExit
T=int(sys.argv[1])
for ph in (0,1):
  for R in range(1,256):
    g=gaps(R,ph,2000)
    if g[-20:]==[2]*20:
        g=gaps(R,ph,T)
        # first index after which all 2? and last non-2
        nz=[i for i,x in enumerate(g) if x!=2]
        print(f"ph={ph} R={R:08b} gaps={len(g)} last non-2 gap index={nz[-1] if nz else -1} at s~{sum(g[:nz[-1]+1]) if nz else 0}; tail non-2 count in last half: {sum(1 for i in nz if i>len(g)//2)}")
