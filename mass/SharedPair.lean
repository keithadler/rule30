import MixedBalance
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier Endpoint Continuation MixedClock Frame80
namespace GapBalance
set_option maxHeartbeats 4000000

/-- Index a later reset in the gap sequence of any earlier reset. -/
theorem reset_index {y t a : Nat} (le : t≤a) (zt : readBit y t=false)
    (za : readBit y a=false) (live : SurvivesTo y (a+11)) :
    ∃ k, atGap y t k=a ∧ t+6*k≤a := by
  suffices go : ∀ d k, atGap y t k+d=a → ∃ j, atGap y t j=a from by
    obtain ⟨j,h⟩ := go (a-t) 0 (by rw [atGap];omega)
    exact ⟨j,h,h ▸ (span y t j).1⟩
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro k e
    by_cases eq : d=0
    · exact ⟨k,by omega⟩
    have ok : SurvivesTo y (atGap y t k+11) := survivesTo_mono (by omega) live
    have low : gap y (atGap y t k)≤d := by
      apply Nat.le_of_not_gt
      intro bad
      have u := gap_spec ok (zeroAt zt k ok) d (by omega)
      rw [e,za,decide_eq_true (by omega)] at u
      contradiction
    have := sizeGap y (atGap y t k)
    exact ih (d-gap y (atGap y t k)) (by omega) (k+1) (by rw [atGap,MixedClock.advance];omega)

/-- Nonempty interior consisting of a six. The two disjoint words are
6,6,6 and 10,6,10. The last branch is decided at observation 40. -/
def motif := block6 ++ (block6 ++ (block6 ++ (block10 ++ (block6 ++ block10))))

theorem motif_ok : Blocks motif ∧ motif.length=44 := by
  exact ⟨.six (.six (.six (.ten (.six (.ten .empty))))),rfl⟩

def Shared (y a : Nat) := readBit y a=false ∧
  tens y a 0=0 ∧ tens y a 1=0 ∧ tens y a 2=0 ∧
  tens y a 3=1 ∧ tens y a 4=0 ∧ tens y a 5=1

theorem motif_shared {y a : Nat} (tr : trace (iter F a y) 41=motif.take 41) :
    Shared y a := by
  have get (i : Nat) (h : i<41) : (motif.take 41)[i]?=some (readBit y (a+i)) := by
    rw [← tr,List.getElem?_eq_getElem (by rw [trace_length];omega),
      trace_getElem _ _ _ h,← reading]
    rfl
  have z : readBit y a=false := Option.some.inj (get 0 (by decide)).symm
  have e0 : readBit y (a+6)=false := Option.some.inj (get 6 (by decide)).symm
  have e1 : readBit y (a+12)=false := Option.some.inj (get 12 (by decide)).symm
  have e2 : readBit y (a+18)=false := Option.some.inj (get 18 (by decide)).symm
  have e3 : readBit y (a+24)=true := Option.some.inj (get 24 (by decide)).symm
  have e4 : readBit y (a+34)=false := Option.some.inj (get 34 (by decide)).symm
  have e5 : readBit y (a+40)=true := Option.some.inj (get 40 (by decide)).symm
  unfold Shared tens
  simp [atGap,MixedClock.advance,gap,Nat.add_assoc,z,e0,e1,e2,e3,e4,e5]

theorem share {y t a : Nat} (le : t≤a) (z : readBit y t=false)
    (live : SurvivesTo y (a+11)) (h : Shared y a) (size : a≤y.log2) :
    Required y t := by
  obtain ⟨k,eq,small⟩ := reset_index le z h.1 live
  have rel (i : Nat) : tens y t (k+i)=tens y a i := by
    unfold tens
    rw [joinGap,eq]
  obtain ⟨_,u,v,w,x,c,d⟩ := h
  have room : k+6≤42*scale y t := by unfold scale;omega
  refine ⟨k+3,k,1,by omega,by omega,.inr (by omega),?_,?_,?_,?_,?_,?_⟩
  · exact (rel 3).trans x
  · exact (rel 5).trans d
  · exact (rel 0).trans u
  · exact (rel 2).trans w
  · intro i hi
    rw [show i=0 by omega]
    exact ((rel 4).trans c).trans ((rel 1).trans v).symm
  · intro i hi
    rw [show i=0 by omega]
#print axioms share
end GapBalance
