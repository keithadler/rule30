import WeightedPacking
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier MixedClock GapBalance FactorGrowth MarkerLift Continuation Endpoint

namespace Weighted
set_option maxHeartbeats 4000000

/-- No assumption on convergence or variation of the ten-frequency. -/
def Dense (Y t s : Nat) :=
  Rich (tens Y t) (1301*s) (600*s) (651*s-50)

theorem necessary {y t s : Nat} (nz : y≠0) (z : readBit y t=false)
    (large : 4≤s) (size : y.log2+t≤2*s) (live : SurvivesTo y (t+19010*s+1)) :
    Dense y t s := by
  unfold Dense
  rw [show 651*s-50=600*s+(51*s-51)+1 by omega]
  exact strong nz z large size live

theorem no_sparse_survivor {y t : Nat} (nz : y≠0) (z : readBit y t=false)
    (low : ∀ M, ∃ s, M≤s ∧ ¬Variety (tens y t) s) : ∃ H, ¬SurvivesTo y H := by
  obtain ⟨s,h,few⟩ := low (y.log2+t+4)
  exact ⟨_,fun live => few (variety nz z (by omega) (by omega) live)⟩

def AllDense (p m Y L : Nat) :=
  ∀ t s, base p m≤s → s≤L → base p m+t≤2*s →
    readBit Y t=false → Dense Y t s

theorem screen {p m b Z L : Nat} (tip : b∈tips)
    (head : Z >>> MarkerLift.width p m=Continuation.marker b)
    (live : SurvivesTo (iter F 26 Z) (budget L)) :
    AllDense p m (iter F 26 Z) L := by
  intro t s l h a z
  have large : 4≤s := by unfold base at l;omega
  have nz : iter F 26 Z≠0 := by
    intro e
    have u := survivesTo_mono (by unfold FactorGrowth.budget;omega : 2≤budget L) live
    rw [e] at u
    exact (by decide +kernel : ¬SurvivesTo 0 2) u
  have := FactorGrowth.small tip head nz
  exact necessary nz z large (by omega) (survivesTo_mono (by unfold FactorGrowth.budget;omega) live)

def Exclusion (p m b L H : Nat) := ∀ Z, Z >>> MarkerLift.width p m=Continuation.marker b →
    trace Z 26=fixedWord → Mixed (iter F 26 Z) (run (m+1)) H →
    AllDense p m (iter F 26 Z) L → ¬SurvivesTo (iter F 26 Z) H

theorem mass_iff : MassDiverges ↔ ∀ b∈tips, ∀ p, p<16 → ∀ M,
    ∃ m L H, M≤m ∧ base p m≤L ∧ Exclusion p m b L H := by
  rw [GapBalance.mass_iff]
  constructor
  · intro tests b tip p hp M
    obtain ⟨m,H,l,test⟩ := tests b tip p hp M
    exact ⟨m,base p m,H,l,Nat.le_refl _,fun Z h w mix _ => test Z h w mix⟩
  intro tests b tip p hp M
  obtain ⟨m,L,H,l,_,test⟩ := tests b tip p hp M
  refine ⟨m,max H (budget L),l,?_⟩
  rintro Z head fixed ⟨j,l,z,g,past,finish,pair,all⟩ live
  exact test Z head fixed ⟨j,l,z,g,past,finish,pair,
    fun t lo hi => all t lo (by omega)⟩
    (screen tip head (survivesTo_mono (by omega) live)) (survivesTo_mono (by omega) live)

#print axioms necessary
#print axioms no_sparse_survivor
#print axioms screen
#print axioms mass_iff
end Weighted
