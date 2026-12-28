import TenSuffix
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier Endpoint Repeat84
namespace FirstTen
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem deadline {a q y : Nat} (l : cut a+16≤q) (h : q≤cut a+31)
    (tip : y >>> q ∈ deepTips) (tr : trace y 166=introWord)
    (post : ClockAfter y (cut a)) : ¬SurvivesTo y (cut a+41) := by
  intro ok
  let x := y >>> cut a
  have t : x >>> (q-cut a)∈deepTips := by
    unfold x
    rwa [← Nat.shiftRight_add,Nat.add_sub_of_le (by omega : cut a≤q)]
  apply all_dead (by omega) (by omega) x t
  apply (shrink a x (H:=129) (by decide) (by decide)).mp
  have id : y=family (copies a) x := identify tr post
  rw [← id,show cut a-88+129=cut a+41 by have := length a;omega]
  exact ok

theorem sharp (a : Nat) : ∃ y, y >>> (cut a+31)∈deepTips ∧ trace y 166=introWord ∧
    ClockAfter y (cut a) ∧ SurvivesTo y (cut a+40) ∧ ¬SurvivesTo y (cut a+41) := by
  let y := family (copies a) witness
  have top : y >>> (cut a+31)∈deepTips := by
    unfold y cut
    rw [Nat.shiftRight_add,high]
    exact edge.1
  have tr : trace y 166=introWord := initial _ _
  have p : ClockAfter y (cut a) := by
    intro i l
    exact low_clock _ _ _ (by unfold cut at l;rw [boundary_eq] at l;omega)
  refine ⟨y,top,tr,p,?_,deadline (a:=a) (by omega) (by omega) top tr p⟩
  have s := (shrink a witness (H:=128) (by decide) (by decide)).mpr edge.2
  rwa [show cut a-88+128=cut a+40 by have := length a;omega] at s
#print axioms deadline
#print axioms sharp
end FirstTen
