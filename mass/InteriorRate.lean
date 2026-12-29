import WaveGeneral
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier MixedClock
namespace CountLift.Header.Interior
open Pullback

/-- Count actual completed tens up to any observation horizon. -/
theorem duration {Y H n : Nat} (nz : Y≠0) (z : readBit Y 0=false)
    (live : SurvivesTo Y H) (cap : (Events Y 0 H).length≤n) :
    H≤Pullback.horizon Y n := by
  apply Nat.le_of_not_gt
  intro bad
  obtain ⟨v,h,lim,_⟩ := Pullback.forced (n:=n) nz z (survivesTo_mono (by omega) live)
  have lo := (Spatial.count h).2
  unfold Events at cap lo
  rw [show H-10=(v+1-10)+(H-10-(v+1-10)) by omega,
    List.range_add,List.filter_append,List.length_append] at cap
  omega

theorem rate_at {Y H : Nat} (nz : Y≠0) (z : readBit Y 0=false) (live : SurvivesTo Y H) :
    let n := (Events Y 0 H).length
    let W := Y.log2+20
    15^n*(W+H)≤28^n*(2*W) :=
  Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (duration nz z live (Nat.le_refl _)) _)) (allRate Y _)

theorem sparse_fails {Y H n : Nat} (nz : Y≠0) (z : readBit Y 0=false)
    (few : (Events Y 0 H).length≤n)
    (slow : 28^n*(2*(Y.log2+20))<15^n*(Y.log2+20+H)) : ¬SurvivesTo Y H := by
  intro live
  exact Nat.not_lt_of_ge (Nat.le_trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (duration nz z live few) _))
    (allRate Y n)) slow

#print axioms rate_at
#print axioms sparse_fails
end CountLift.Header.Interior
