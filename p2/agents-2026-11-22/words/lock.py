# From an even time with cells 1..4 = 1110, enumerate all fillings of cells 5..4+F.
# After T steps cells 1..(4+F-T) are determined. Record what happens.
import itertools, sys, collections
F=int(sys.argv[1]); 
def step(row,c):
    n=len(row); out=[]
    for i in range(n-1):
        l = c if i==0 else row[i-1]
        out.append(l ^ (row[i] | row[i+1]))
    return out
res=collections.Counter()
for bits in itertools.product((0,1),repeat=F):
    row=[1,1,1,0]+list(bits); t=0; tr=[]
    hist=[]
    while len(row)>=5 and t<=12:
        if t%2==0: hist.append((t,row[0],tuple(row[:4])))
        row=step(row,t%2); t+=1
    key=(bits[0],tuple((t,r) for t,y,r in hist if y==1 and t>0))
    res[key]+=1
for k,v in sorted(res.items()): print(k,v)
