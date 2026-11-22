import sys
def g0(L,T):
    # L: python int, bit d-1 = depth d (cell -d). zero boundary at cell 0.
    rows=[]
    x=L
    for t in range(T):
        rows.append(x)
        # cell -d: new = x(-d-1) ^ (x(-d) | x(-d+1)); bit d-1: left nb = bit d ; right nb = bit d-2
        x=(x>>1) ^ (x | (x<<1))   # WRONG direction fix below
    return rows
def g0(L,T):
    rows=[]; x=L
    for t in range(T):
        rows.append(x)
        x=(x<<1) ^ (x | (x>>1)) if False else ((x>>1)*0)  # placeholder
    return rows
def step(x):
    # bit d-1 = cell -d. left neighbour (cell -d-1) = bit d  -> (x>>1) aligned at bit d-1
    # right neighbour (cell -d+1) = bit d-2 -> (x<<1) aligned ; cell 0 = 0 automatically
    # new support extends one deeper: handled since (x>>1) only shrinks.. edge: cell -(w+1) new = x(-w-2)^(x(-w-1)|x(-w)) = 0^(0|1)=1 -> need (x<<1)?? no:
    return (x>>1) ^ (x | (x<<1))
