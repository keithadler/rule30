"""Build the three closed sets (certificates). Each line of a certificate: parity strip  (strip as integer, bit i-1 = cell i)."""
from trap import closure
def state(R,t0):
    row=R
    for t in range(t0): row=((row<<1)|(t&1))^(row|(row>>1)); row&=(1<<400)-1
    return row
for name,R,k in (("T35",0,16),("T2",0b100000,19),("T25",0b10011011,31),("T2b",0b10010011001,26)):
    C=closure(state(R,6000)&((1<<k)-1),0,k)
    with open(f"cert_{name}.txt","w") as f:
        f.write(f"# closed set {name}: k={k} cells; lines: boundary-value strip\n")
        for p,s in sorted(C): f.write(f"{p} {s}\n")
    print(name,k,len(C))
