import sys
def rsim(R,ph,T,W=70,show=True):
    row=R; ys=[]
    for t in range(T):
        c=(t+ph)&1
        ys.append(row&1)
        if show: print(f"{t:4d} {c} "+''.join('#' if row>>i&1 else '.' for i in range(W)))
        row=((row<<1)|c)^(row|(row>>1))
    return ys
if __name__=="__main__":
    R=int(sys.argv[1],2); ph=int(sys.argv[2]); T=int(sys.argv[3])
    ys=rsim(R,ph,T)
