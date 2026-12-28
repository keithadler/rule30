import Screen264
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Frame80 PhaseStep MixedClock Adjacent

theorem PackedHeads.sharp264 :
    ∃ h y, h∈reps ∧ Row 264 h y ∧ SurvivesTo y 180 ∧ ¬SurvivesTo y 181 := by
  refine ⟨1101337690433202424432760815348,
    51507418810315534020892860084200537903258149281605378038295929231014361019941206,?_⟩
  unfold Row
  decide +kernel

namespace Frame80

theorem frontier265 : ¬MassDiverges ↔
    ∃ k h y, 265≤k ∧ h∈reps ∧ Residual k h y ∧ ResetConditions k y ∧ Immortal y := by
  rw [combined_failure]
  constructor
  · rintro ⟨k,h,y,lo,head,res,cond,live⟩
    obtain ⟨_,nz,size,low,top⟩ := res.1
    have wide : 265≤k := by
      apply Classical.byContradiction
      intro small
      exact PackedHeads.through264 (by omega) (by omega) head y nz size top low (live _)
    exact ⟨k,h,y,wide,head,res,cond,live⟩
  · rintro ⟨k,h,y,lo,head,res,cond,live⟩
    exact ⟨k,h,y,by omega,head,res,cond,live⟩

theorem mass_iff_screens : MassDiverges ↔ Screens 6 ∧ Screens 10 ∧
    ∀ k h y, 265≤k → h∈reps → Residual k h y → ResetConditions k y →
      AllFour y → ¬Immortal y := by
  constructor
  · intro mass
    have h := mass_split.mp mass
    have ok := four_screens.mp (recurrence_iff.mpr ⟨h.1,h.2.1⟩)
    exact ⟨ok.1,ok.2,fun k a x lo => h.2.2 k a x (by omega)⟩
  · rintro ⟨short,long,none⟩
    apply Classical.byContradiction
    intro bad
    obtain ⟨k,h,y,wide,head,res,cond,live⟩ := frontier265.mp bad
    exact none k h y wide head res cond (four_screens.mpr ⟨short,long⟩ y live) live

#print axioms PackedHeads.sharp264
#print axioms frontier265
#print axioms mass_iff_screens
end Frame80
