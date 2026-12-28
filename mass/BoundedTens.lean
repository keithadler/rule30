import ResetDeadline
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint MixedClock
namespace SixMerge

def TenStarts (U H : Nat) : List Nat :=
  (List.range (H-10)).filter fun i => decide (readBit U i=false ∧ gap U i=10)

theorem count_tens {q b U n : Nat} (tip : b∈tips) (s : Six q b U)
    (live : SurvivesTo U (boundary q n)) :
    n ≤ (TenStarts U (boundary q n)).length := by
  induction n with
  | zero => omega
  | succ n ih =>
    have l : boundary q n ≤ boundary q (n+1) := by rw [boundary_succ];omega
    have prev := ih (survivesTo_mono l live)
    obtain ⟨j,lo,hi,z,g,_⟩ := many_tens tip s live n (by omega)
    let a := boundary q n-10
    let d := boundary q (n+1)-10-a
    let w := ((List.range d).map (a + ·)).filter fun i => decide (readBit U i=false ∧ gap U i=10)
    have mem : j ∈ w := by
      refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨j-a,List.mem_range.mpr ?_,?_⟩,
        decide_eq_true ⟨z,g⟩⟩ <;> simp only [d,a] <;> omega
    have pos := List.length_pos_of_mem mem
    have eq : TenStarts U (boundary q (n+1)) = TenStarts U (boundary q n) ++ w := by
      unfold TenStarts
      rw [show boundary q (n+1)-10=a+d by unfold d a;omega,List.range_add,List.filter_append]
    rw [eq,List.length_append]
    omega

theorem bounded_termination {q b U n : Nat} (tip : b∈tips) (s : Six q b U)
    (bound : (TenStarts U (boundary q (n+1))).length ≤ n) :
    ¬SurvivesTo U ((2^(n+1)-1)*(q+465)) := by
  intro live
  exact Nat.not_succ_le_self n (Nat.le_trans (count_tens (n:=n+1) tip s live) bound)
#print axioms count_tens
#print axioms bounded_termination
end SixMerge
