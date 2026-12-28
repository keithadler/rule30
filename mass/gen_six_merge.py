"""Generate six inverse rows. Lean checks their traces, common upper bits and merge."""
def inverse(gaps):
    word = ''.join('0'+'1'*(d-1) for d in gaps)
    a, b, y = int(word[::-1], 2), 0, 0
    for i in range(len(word)):
        y |= (a & 1) << i
        b, a = a, (a >> 1) ^ (a | b)
    return y

print('''import JointBarrier
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint WaveReturn
namespace SixMerge
set_option maxRecDepth 60000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 4096

def word (a : Bool) (i : Fin 3) := Paired.prefix182 a ++ JointThird.tail26 i
def row (a : Bool) (i : Fin 3) : Nat :=
  match a,i with''')
for a,p in [('false',[10,6]),('true',[6,10])]:
    for i,t in enumerate(([10,10,6],[10,6,10],[6,10,10])):
        print(f'  | {a}, {i} => {inverse([6]*26+[10]+p+t+[6]*489)}')
print('''
theorem check (a : Bool) (i : Fin 3) :
    row a i<2^3142 ∧ trace (row a i) 208=word a i ∧
    row a i >>> 2726=row false 0 >>> 2726 ∧
    iter F 208 (row a i)=iter F 208 (row false 0) := by
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> cases a <;> decide +kernel

theorem fixed : trace (row false 0) 3142=word false 0 ++ sixes 489 := by decide +kernel
#print axioms check
#print axioms fixed
end SixMerge''')
