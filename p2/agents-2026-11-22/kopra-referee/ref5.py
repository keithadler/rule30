import random
random.seed(5)
J=14
for tr in range(6):
    w=random.choice([0,1,5,40,200]); x=[random.randint(0,1) for _ in range(w)]+[0]*4100
    seen=[set() for _ in range(J+1)]; det=[dict() for _ in range(J+1)]; okdet=True; hist=[]
    for t in range(4000):
        c=t%2
        if t%2==0:
            hist.append(tuple(x[:J]))
            if t>=2000:
                for j in range(1,J+1): seen[j].add(tuple(x[:j]))
            if len(hist)>=2:
                for j in range(3,J+1):
                    k=hist[-2][:j]; v=hist[-1][:j-2]
                    if det[j].setdefault(k,v)!=v: okdet=False
        x=[(x[i-1] if i else c)^(x[i]|x[i+1]) for i in range(len(x)-1)]+[0]
    cnt=[len(seen[j]) for j in range(1,J+1)]
    print(w,cnt,"det:",okdet,"bound ok:",all(cnt[j-1]>=(j+1)//2+1 for j in range(1,J+1)),"strict:",all(cnt[j-1]>cnt[j-3] for j in range(3,J+1)))
