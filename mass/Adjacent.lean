import Ruliology.CellularAutomata.Rule30ZeroCoastBridge
open Ruliology.CellularAutomata
open Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge

/-!
A necessary condition on any permanent B35 survivor. Every late reset
of one chosen orbit produces an adjacent repair with high bits 110.
The original orbit may need to be replaced by one with odd top index.
-/
namespace Adjacent

def Immortal (y : Nat) := ∀ H, SurvivesTo y H

theorem nonzero {y : Nat} (s : Immortal y) : y ≠ 0 := by
  intro e
  exact noMass_zero_two y (by simp [e,popcount_zero]) (s 2)

/-- The highest two bits of every nonzero image are both live. -/
theorem second {y : Nat} (nz : y ≠ 0) (t : Nat) :
    (iter F (t+1) y).testBit (y.log2+t) = true := by
  obtain ⟨hi,top⟩ := Rule30PeriodTwoWidth13.iter_top y nz t
  rw [iter,F_testBit,Nat.testBit_lt_two_pow hi,top]
  rfl

theorem third {y : Nat} (nz : y ≠ 0) (t : Nat) :
    (iter F (t+2) y).testBit (y.log2+t) = false := by
  have top := (Rule30PeriodTwoWidth13.iter_top y nz (t+1)).2
  rw [← Nat.add_assoc] at top
  rw [iter,F_testBit,top,second nz t]
  rfl

theorem odd_conflict {x k : Nat} (small : x < 2^k) (odd : k % 2 = 1)
    (a : Immortal x) (b : Immortal (x+2^k)) : False := by
  have fixed (u : Nat) (s : Immortal u) : (iter F k u).testBit 0 = true := by
    obtain ⟨_,_,bits⟩ := (survivesTo_iff_prefB35 u (k+1)).mp (s _)
    exact (bits k (by omega)).trans (by simp [Rule30SpacingRenormalization.boundary,odd])
  have diff := (trace_bit_depends_on_seed_bit k x small).1.2.2.2
  unfold Rule30PeriodTwoWidth13.tr at diff
  rw [fixed x a, fixed _ b] at diff
  contradiction

/-- The repaired seed is permanent, the parent eventually dies, and
their highest live bits are adjacent. The parent begins with 10. -/
def Bad (k : Nat) : Prop :=
  ∃ x : Nat, 2 ≤ k ∧ x < 2^k ∧ x.testBit (k-1) = true ∧
    x.testBit (k-2) = false ∧ SurvivesTo x k ∧
    (∃ H, ¬ SurvivesTo x H) ∧ Immortal (x+2^k)

theorem split_top {z k : Nat} (high : z < 2^(k+1)) (live : z.testBit k = true) :
    z = z % 2^k + 2^k := by
  have low : 2^k ≤ z := by
    apply Nat.le_of_not_gt
    intro small
    rw [Nat.testBit_lt_two_pow small] at live
    contradiction
  rw [Nat.pow_succ] at high
  rw [Nat.mod_eq_sub_mod low, Nat.mod_eq_of_lt (by omega)]
  omega

def Preferred (y : Nat) : Prop := Immortal y ∧
  (y.log2 % 2 = 1 ∨ ¬ ∃ x, Immortal x ∧ x.log2 % 2 = 1)

theorem choose_orbit (ex : ∃ y, Immortal y) : ∃ y, Preferred y := by
  classical
  by_cases h : ∃ x, Immortal x ∧ x.log2 % 2 = 1
  · obtain ⟨x,s,p⟩ := h
    exact ⟨x,s,Or.inl p⟩
  · obtain ⟨x,s⟩ := ex
    exact ⟨x,s,Or.inr h⟩

theorem at_reset_row {y r : Nat} (pref : Preferred y) (hr : 1 ≤ r)
    (reset : (iter F (2*r) y).testBit 0 = false) :
    let k := y.log2+2*r
    ∃ x : Nat, 2 ≤ k ∧ x < 2^k ∧ x.testBit (k-1) = true ∧
      x.testBit (k-2) = false ∧ SurvivesTo x k ∧
      (∃ H, ¬ SurvivesTo x H) ∧ Immortal (x+2^k) ∧ iter F (2*r) y = x+2^k := by
  classical
  let k := y.log2+2*r
  let z := iter F (2*r) y
  let x := z % 2^k
  have nz := nonzero pref.1
  have large : 2 ≤ k := by unfold k; omega
  have small : x < 2^k := Nat.mod_lt _ (Nat.pow_pos (by decide))
  obtain ⟨hi,top⟩ := Rule30PeriodTwoWidth13.iter_top y nz (2*r)
  have eq : z = x+2^k := split_top hi top
  have perm : Immortal z := fun H =>
    (survivesTo_shift_at_even_zero y r H (pref.1 _) reset).1
  have bit1 : x.testBit (k-1) = true := by
    unfold x
    rw [Nat.testBit_mod_two_pow,decide_eq_true (by omega : k-1 < k), Bool.true_and]
    have h := second nz (2*r-1)
    rw [show 2*r-1+1 = 2*r by omega,
      show y.log2+(2*r-1) = k-1 by unfold k; omega] at h
    exact h
  have bit2 : x.testBit (k-2) = false := by
    unfold x
    rw [Nat.testBit_mod_two_pow,decide_eq_true (by omega : k-2 < k), Bool.true_and]
    have h := third nz (2*r-2)
    rw [show 2*r-2+2 = 2*r by omega,
      show y.log2+(2*r-2) = k-2 by unfold k; omega] at h
    exact h
  have plus : Immortal (x+2^k) := eq ▸ perm
  refine ⟨x,large,small,bit1,bit2,(survivesTo_mod_pow2 z k).mpr (perm k),?_,plus,eq⟩
  apply Classical.byContradiction
  intro no
  have sx : Immortal x := fun H => Classical.byContradiction (fun h => no ⟨H,h⟩)
  by_cases odd : k % 2 = 1
  · exact odd_conflict small odd sx plus
  have low : 2^(k-1) ≤ x := by
    apply Nat.le_of_not_gt
    intro u
    rw [Nat.testBit_lt_two_pow u] at bit1
    contradiction
  have logEq := (Nat.log2_eq_iff (nonzero sx)).mpr
    ⟨low,by rw [show k-1+1=k by omega]; exact small⟩
  rcases pref.2 with p | none
  · unfold k at odd; omega
  · exact none ⟨x,sx,by omega⟩

theorem at_reset {y r : Nat} (pref : Preferred y) (hr : 1 ≤ r)
    (reset : (iter F (2*r) y).testBit 0 = false) : Bad (y.log2+2*r) := by
  obtain ⟨x,a,b,c,d,e,f,g,_⟩ := at_reset_row pref hr reset
  exact ⟨x,a,b,c,d,e,f,g⟩

/-- Every sufficiently late block of ten bit indices contains a permanent
adjacent repair, all obtained from the same orbit and all of one parity. -/
theorem dense (ex : ∃ y, Immortal y) :
    ∃ p, ∀ L, p+2 ≤ L → ∃ k, L ≤ k ∧ k < L+10 ∧ k % 2 = p % 2 ∧ Bad k := by
  obtain ⟨y,pref⟩ := choose_orbit ex
  refine ⟨y.log2,?_⟩
  intro L large
  let r := (L-y.log2+1)/2
  obtain ⟨d,hd,reset,_⟩ :=
    survivesTo_exists_reset_in_five_even_steps y r 1 (by decide) (pref.1 _)
  refine ⟨y.log2+2*(r+d),?_,?_,?_,at_reset pref ?_ reset⟩ <;> unfold r <;> omega

def ClearBlocks := ∀ N : Nat, ∃ L, N ≤ L ∧ ∀ k, L ≤ k → k < L+10 → ¬ Bad k

theorem clear_iff : ClearBlocks ↔ MassDiverges := by
  rw [← finite_seeds_terminate_iff_mass_diverges]
  constructor
  · intro clear y
    apply Classical.byContradiction
    intro no
    have perm : Immortal y := fun H => Classical.byContradiction (fun h => no ⟨H,h⟩)
    obtain ⟨p,hp⟩ := dense ⟨y,perm⟩
    obtain ⟨L,le,free⟩ := clear (p+2)
    obtain ⟨k,lo,hi,_,bad⟩ := hp L le
    exact free k lo hi bad
  · intro term N
    refine ⟨N,by omega,?_⟩
    rintro k _ _ ⟨x,_,_,_,_,_,_,live⟩
    obtain ⟨H,dead⟩ := term (x+2^k)
    exact dead (live H)

#print axioms at_reset
#print axioms dense
#print axioms clear_iff
end Adjacent
