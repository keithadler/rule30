import Screen272
import MixedFrontier
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Frame80 PhaseStep MixedClock Adjacent

namespace Frame80

theorem frontier273 : ¬MassDiverges ↔
    ∃ k h y, 273≤k ∧ h∈reps ∧ Residual k h y ∧ ResetConditions k y ∧ MixedConditions y ∧ Immortal y := by
  rw [mixed_frontier]
  constructor
  · rintro ⟨k,h,y,lo,head,res,cond,mixed,live⟩
    obtain ⟨_,nz,size,low,top⟩ := res.1
    have wide : 273≤k := by
      apply Classical.byContradiction
      intro small
      exact PackedHeads.through272 (by omega) (by omega) head y nz size top low (live _)
    exact ⟨k,h,y,wide,head,res,cond,mixed,live⟩
  · rintro ⟨k,h,y,lo,head,res,cond,mixed,live⟩
    exact ⟨k,h,y,by omega,head,res,cond,mixed,live⟩

#print axioms frontier273
end Frame80
