"""Enumerate candidate extensions. Lean verifies coverage and termination."""
from gen_history import edge

def small(x):
    for _ in range(4):
        x=(x<<84)+5720487927625727933406857
    for _ in range(166):
        x=edge(x)
    return (x<<84)+9033412154058778556068118

def passes(x,n):
    y=small(x)
    last=0
    for t in range(88+n):
        if y&1:
            if t-last>=10: return False
        elif t:
            if t-last not in (6,10): return False
            last=t
        y=(y>>1)^(y|(y<<1))
    return True

print('''import TenSearch
open Ruliology.CellularAutomata Rule30ZeroCoastBridge Endpoint
namespace FirstTen
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096
private theorem c0 : Cover 0 [0] := base''')
s=[0]
for n in range(1,32):
    s=[z for a in s for z in (a,a+(1<<(n-1))) if passes(z,n)]
    print(f'private theorem c{n} : Cover {n} {s} := grow c{n-1} (by decide +kernel)')
    if n>=16:
        print(f'private theorem d{n} : Dead {n} := close (by decide) c{n} (by decide +kernel)')
print('''theorem all_dead {n : Nat} (l : 16≤n) (h : n≤31) : Dead n := by''')
print('  rcases (show '+' ∨ '.join(f'n={i}' for i in range(16,32))+' by omega) with '+'|'.join(['rfl']*16))
for n in range(16,32):
    print(f'  · exact d{n}')
print('''def witness := 70770313 + 2^31 * deepTips[1]!
theorem edge : witness >>> 31 ∈ deepTips ∧ SurvivesTo (small witness) 128 := by decide +kernel
#print axioms all_dead
#print axioms edge
end FirstTen''')
