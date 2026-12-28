import CountBudget
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint FiniteTransfer
namespace CountLift
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

-- Depth is measured in pairs of ticks. Every node is a possible starting reset.
def tree (d : Nat) : List Word :=
  [] :: ((if 3≤d then (tree (d-3)).map (block6 ++ ·) else []) ++
         (if 5≤d then (tree (d-5)).map (block10 ++ ·) else []))
termination_by d
decreasing_by all_goals omega

theorem contains {w : Word} (legal : Blocks w) {d : Nat} (h : w.length≤2*d) :
    w∈tree d := by
  induction legal generalizing d with
  | empty => rw [tree];exact List.mem_cons_self
  | six l ih =>
    rw [List.length_append,show block6.length=6 by rfl] at h
    rw [tree,ite_eq_left (by omega : 3≤d)]
    exact List.mem_cons.mpr (.inr (List.mem_append.mpr (.inl
      (List.mem_map.mpr ⟨_,ih (d:=d-3) (by omega),rfl⟩))))
  | ten l ih =>
    rw [List.length_append,show block10.length=10 by rfl] at h
    rw [tree,ite_eq_left (by omega : 5≤d)]
    exact List.mem_cons.mpr (.inr (List.mem_append.mpr (.inr
      (List.mem_map.mpr ⟨_,ih (d:=d-5) (by omega),rfl⟩))))

def capacity (d : Nat) := (tree d).length

theorem capacity_eq (d : Nat) : capacity d =
    (if 3≤d then capacity (d-3) else 0)+(if 5≤d then capacity (d-5) else 0)+1 := by
  unfold capacity
  rw [tree,List.length_cons,List.length_append]
  split <;> split <;> simp

end CountLift
