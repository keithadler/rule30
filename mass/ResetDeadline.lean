import ShortRun
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins Frame80 PhaseStep MassFrontier
namespace Repeat84
set_option maxRecDepth 10000

theorem short_bound {n y : Nat} (big : 85≤n) (odd : n%2=1)
    (same : ∀ i, i<n → readBit y i = clock i) (gap : y%2^(n+8)=y%2^n) :
    SurvivesTo y n ∧ ¬SurvivesTo y (n+8) := by
  let m := (n-84)/84
  let r := n%84
  have eq : n=84*(m+1)+r := by unfold m r; omega
  have hi : r<84 := by unfold r; omega
  obtain ⟨s,c⟩ := allShort r hi (by omega)
  let z := rep wave (m+1) (wave%2^r)
  have b : SurvivesTo z n ∧ ¬SurvivesTo z (n+8) := by
    rw [eq]
    have a := c
    simp only [safe8,Bool.and_eq_true,decide_eq_true_eq] at a
    exact period8 _ _ c m _ a.1
  have lt (j : Nat) : rep wave j (wave%2^r) < 2^(84*j+r) := by
    induction j with
    | zero => simp only [rep,Nat.mul_zero,Nat.zero_add]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
    | succ j ih =>
      rw [show 84*(j+1)+r=84+(84*j+r) by omega]
      exact join_lt (by decide : wave<2^84) ih
  have modEq : y%2^n = rep wave (m+2) 0 %2^n := by
    apply (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mp
    apply List.ext_getElem
    · rw [trace_length,trace_length]
    intro i a _
    rw [trace_length] at a
    rw [trace_getElem _ _ _ a,trace_getElem _ _ _ a]
    exact (same i a).trans (wave_read (m+1) 0 i (by omega)).symm
  have e := rep_congr wave (wave%2^r) (rep wave 1 0) (m+1) r
    (by rw [Nat.mod_mod]; simp [rep,join])
  rw [← eq,Nat.mod_eq_of_lt (by rw [eq]; exact lt (m+1) : z<2^n)] at e
  have ext (j : Nat) : rep wave j (rep wave 1 0) = rep wave (j+1) 0 := by
    induction j with
    | zero => rfl
    | succ j ih => exact congrArg (join 84 wave) ih
  rw [ext] at e
  rw [← survivesTo_mod_pow2 y n,← survivesTo_mod_pow2 y (n+8),gap,modEq,← e]
  exact b

/-- At every reset, a live bit is required in the next eight positions
after any odd-length all-short prefix of length at least 85. -/
theorem reset_forced {y t n : Nat} (big : 85≤n) (odd : n%2=1)
    (s : SurvivesTo y (2*t+(n+8))) (same : ∀ i, i<n → readBit y (2*t+i) = clock i) :
    (iter F (2*t) y) / 2^n % 256 ≠ 0 := by
  have a : ∀ i, i<n → readBit (iter F (2*t) y) i = clock i := by
    intro i hi
    unfold readBit
    rw [← iter_F_add]; exact same i hi
  have zero : (iter F (2*t) y).testBit 0 = false := a 0 (by omega)
  have u := (survivesTo_shift_at_even_zero y t (n+8) s zero).1
  intro h
  apply (short_bound big odd a _).2 u
  rw [Nat.pow_add,Nat.mod_mul,show (2:Nat)^8=256 by decide,h]
  simp

theorem must_switch {y t : Nat} (nz : y≠0) (par : y.log2%2=1)
    (big : 83≤y.log2+2*t) (s : SurvivesTo y (y.log2+4*t+10))
    (zero : (iter F (2*t) y).testBit 0 = false) :
    ∃ i, 0<i ∧ i < y.log2+2*t+2 ∧ readBit y (2*t+i) ≠ clock i := by
  apply Classical.byContradiction
  intro no
  have a (i : Nat) (hi : i<y.log2+2*t+2) : readBit y (2*t+i) = clock i := by
    by_cases e : i=0
    · subst i; exact zero
    exact Classical.byContradiction (fun h => no ⟨i,by omega,hi,h⟩)
  have f := reset_forced (t:=t) (n:=y.log2+2*t+2) (by omega) (by omega)
    (by rw [show 2*t+(y.log2+2*t+2+8)=y.log2+4*t+10 by omega]; exact s) a
  have hi := (Rule30PeriodTwoWidth13.iter_top y nz (2*t)).1
  have lt := Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show y.log2+2*t+1 ≤ y.log2+2*t+2 by omega))
  rw [Nat.div_eq_of_lt lt] at f
  exact f rfl
#print axioms short_bound
#print axioms reset_forced
#print axioms must_switch
end Repeat84

namespace Repeat84
set_option maxRecDepth 10000
theorem eight_sharp : ∃ y : Nat, y<2^177 ∧ (∀ i, i<177 → readBit y i = clock i) ∧
    SurvivesTo y 184 ∧ ¬SurvivesTo y 185 := by
  let y := rep wave 2 (wave%2^9)
  have small : y<2^177 := by unfold y; decide +kernel
  have tr : ∀ i, i<177 → readBit y i = clock i := by
    intro i hi
    have eq : y%2^177 = rep wave 3 0%2^177 := by unfold y; decide +kernel
    exact (read_congr eq i hi).trans (wave_read 2 0 i (by omega))
  exact ⟨y,small,tr,by unfold y; decide +kernel,
    (short_bound (by decide : 85≤177) (by decide) tr (by unfold y; decide +kernel)).2⟩
#print axioms eight_sharp
end Repeat84
