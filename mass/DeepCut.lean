import DeepBlock
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier MixedClock CountLift.Header.Spatial
namespace DiagonalLedger

theorem lowSix {Y : Nat} (ok : passes Y) : Y%64=22 := by
  have a : ∀ i, i<departure Y → Y.testBit i=Repeat84.wave.testBit (i%84) := (scan_spec Y _).2.1
  have q : Y%2^6=22 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases h : i<6
    · rw [a i (Nat.lt_of_lt_of_le h ok.1),decide_eq_true h,Bool.true_and]
      rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    rw [decide_eq_false h,Bool.false_and, Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (show 22<2^6 by decide) (Nat.pow_le_pow_right (by decide) (by omega)))]
  exact q

theorem cut {Y : Nat} (small : Y%2^47<2^20) (z : readBit Y 0=false) :
    ∃ i, i<5 ∧ ¬passes (orbit Y i) := by
  apply Classical.byContradiction
  intro no
  have ok : ∀ i, i<5 → passes (orbit Y i) :=
    fun i l => Classical.byContradiction (fun e => no ⟨i,l,e⟩)
  have k := lowSix (Y:=Y) (ok 0 (by decide))
  have r : Y%2^47%64=22 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 64∣2^47)]
    exact k
  have stop := searchRejects (twenty small r)
  have l := (Nat.log2_lt (show Y%2^47≠0 by omega)).mpr small
  have g := (survivesTo_mod_pow2 Y 47).mpr (survivesTo_mono (by decide) (finitePass z ok))
  exact stop (survivesTo_mono (by unfold startTime;omega) g)

#print axioms cut
end DiagonalLedger
