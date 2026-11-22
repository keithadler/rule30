import sys
R=int(sys.argv[1],2); ph=int(sys.argv[2]); T=int(sys.argv[3]); P=int(sys.argv[4])
row=R; hist=[]
K=200
for t in range(T):
    hist.append(row&((1<<K)-1))
    row=((row<<1)|((t+ph)&1))^(row|(row>>1))
    row&=(1<<(T-t+K))-1
# depth of period-P agreement at time t: number of low cells where hist[t]==hist[t-P]
def d(t,P):
    x=hist[t]^hist[t-P]
    return (x&-x).bit_length()-1 if x else K
for P in (4,8,16,32,64):
    ds=[d(t,P) for t in range(P,T)]
    # running min over windows
    pts=[100,300,1000,3000,10000,30000,T-1-P]
    print("P",P,[ (p, min(ds[p-50:p])) for p in pts if p<len(ds)])
for t in range(T-16,T): print(t,''.join('#' if hist[t]>>i&1 else '.' for i in range(90)))
