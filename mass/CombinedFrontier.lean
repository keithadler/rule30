import MixedTriple
import HeadSwitch
import PackedSharp
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Frame80 Adjacent MixedClock

namespace Frame80

def ResetConditions (k y : Nat) : Prop :=
  (∃ j, 74≤j ∧ j+6<k-99 ∧ readBit y j=false ∧ gap y j=10 ∧
    ∀ i, i≤j-74 → readBit y (74+i)=Repeat84.clock i) ∧
  (∀ s, ∃ u, s≤u ∧ u<k+2*s-63 ∧ Triple y u) ∧
  ∀ s, 5163≤s →
    (∃ j, s≤j ∧ j<k+2*s-1022 ∧ PairAt y j false) ∧
    (∃ j, s≤j ∧ j<k+2*s-851 ∧ PairAt y j true)

theorem combined_failure : ¬MassDiverges ↔
    ∃ k h y, 257≤k ∧ h∈reps ∧ Residual k h y ∧ ResetConditions k y ∧ Immortal y := by
  rw [failure_iff]
  constructor
  · rintro ⟨k,h,y,lo,head,res,live⟩
    obtain ⟨_,nz,size,low,top⟩ := res.1
    have wide : 257≤k := by
      apply Classical.byContradiction
      intro small
      exact PackedHeads.through256 lo (by omega) head y nz size top low (live _)
    refine ⟨k,h,y,wide,head,res,⟨HeadOrbit.firstTen wide head res.1 (live _),
      fun s => triple_window wide head res.1 s (live _),?_⟩,live⟩
    intro s late
    simpa only [size] using MixedClock.window nz late (live _)
  · rintro ⟨k,h,y,lo,head,res,_,live⟩
    exact ⟨k,h,y,by omega,head,res,live⟩

#print axioms combined_failure
end Frame80
