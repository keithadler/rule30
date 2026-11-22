# full two-sided Rule 30 on record seed: left depths 1..19 = 1010110111000111101, right cells 1.. = 111010, phase 1 (center starts 1)
def sim(left,right,c0,T):
    cells={}
    for d,ch in enumerate(left,1): cells[-d]=int(ch)
    for d,ch in enumerate(right,1): cells[d]=int(ch)
    cells[0]=c0
    col=[]
    for t in range(T):
        col.append(cells.get(0,0))
        lo=min(cells)-1;hi=max(cells)+1
        cells={i:cells.get(i-1,0)^(cells.get(i,0)|cells.get(i+1,0)) for i in range(lo,hi+1)}
    return col
for c0 in (0,1):
    col=sim("1010110111000111101","111010",c0,60)
    f=next(t for t in range(60) if col[t]!=(c0+t)%2)
    print('c0',c0,'first failure of alternation at t=',f, ''.join(map(str,col[:45])))
# one-sided no-11 record check a=20 left 01100100011010001011
for ph in (0,1):
    row=int("01100100011010001011"[::-1],2); pe=0; res=None
    for t in range(200):
        c=(t+ph)&1
        if c:
            if not row&1: res=('col-1',t);break
        else:
            e=1-(row&1)
            if e and pe: res=('11',t);break
            pe=e
        row=(row>>1)^(row|(row<<1)|c)
    print('ph',ph,res)
print('orientations')
L="1010110111000111101";R="111010"
for l in (L,L[::-1]):
    for r in (R,R[::-1]):
        for c0 in (0,1):
            col=sim(l,r,c0,80)
            f=next((t for t in range(80) if col[t]!=(c0+t)%2),None)
            print(l,r,c0,f)
