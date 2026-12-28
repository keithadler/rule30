import Drop
import RepairTransfer
import Ruliology.CellularAutomata.Rule30ConeTip
open Ruliology.CellularAutomata
open Rule30ZeroCoastBridge Rule30ZeroBoundary.IntegerForm ForcedGrowth
namespace MassFrontier

/-- XOR of the k negated cells immediately inside the incoming diagonal. -/
def parity (x k : Nat) := Rule30ConeTip.chain (rowOfNat x) 2 k

theorem next_diff {x k : Nat} (lt : x < 2^k) :
    xor (readBit x (k+1)) (readBit (x+2^k) (k+1)) = !parity x k := by
  obtain ⟨hi,modEq,a,b⟩ := add_two_pow_mod_and_bits lt
  have same : ∀ i, i ≠ k+1 → rowOfNat x i = rowOfNat (x+2^k) i := by
    rintro (_|i) ne
    · rfl
    change x.testBit i = (x+2^k).testBit i
    by_cases small : i < k
    · conv => lhs; rw [← modEq,Nat.testBit_mod_two_pow]
      simp [small]
    · have h : k+1 ≤ i := by omega
      have bound := Nat.pow_le_pow_right (by decide : 0 < 2) h
      rw [(add_two_pow_mod_and_bits (Nat.lt_of_lt_of_le hi bound)).2.2.1,
        (add_two_pow_mod_and_bits (show x < 2^i by omega)).2.2.1]
  have diff : xor (rowOfNat x (k+1)) (rowOfNat (x+2^k) (k+1)) = true := by
    rw [rowOfNat,rowOfNat,a,b]; rfl
  have p := Rule30ConeTip.diag (by omega) same diff (k+1) 1 (by decide) (by omega)
  rw [zrow_rowOfNat_col1,zrow_rowOfNat_col1,Rule30ConeTip.chain_succ,
    Rule30ZeroBoundary.zrow_wall] at p
  exact p.trans (by simp [parity])

theorem add_fork {h x : Nat} (hh : 6 ≤ h) (lt : x < 2^h)
    (ok : SurvivesTo x (h+1)) :
    SurvivesTo (x+2^h) (h+1) ↔ readBit x (h-6) = false := by
  let y := x
  obtain ⟨_,_,eq,flip⟩ := (trace_bit_depends_on_seed_bit h x lt).1
  unfold Rule30PeriodTwoWidth13.tr at flip
  have shape : trace y h = trace y (h-6) ++ trace (iter F (h-6) y) 6 := by
    rw [← trace_add, Nat.sub_add_cancel hh]
  change SurvivesTo y (h+1) at ok
  unfold SurvivesTo at ok ⊢
  rw [trace_succ_right,shape,List.append_assoc] at ok
  rw [trace_succ_right,eq,flip]
  change accept (trace y h ++ [!(iter F h y).testBit 0]) = true ↔ _
  rw [shape,List.append_assoc]
  have step := last_flip (trace y (h-6)) (readBit y (h-6))
    (readBit (iter F (h-6) y) 1) (readBit (iter F (h-6) y) 2)
    (readBit (iter F (h-6) y) 3) (readBit (iter F (h-6) y) 4)
    (readBit (iter F (h-6) y) 5) (readBit y h) ok
  have res : accept ((trace y (h-6)) ++
      (trace (iter F (h-6) y) 6 ++ [!(iter F h y).testBit 0])) = !readBit y (h-6) := step
  rw [res,Bool.not_eq_true']

theorem odd_read {y h : Nat} (odd : h % 2 = 1) (ok : SurvivesTo y (h+1)) :
    readBit y h = true := by
  obtain ⟨g,_,bits⟩ := (survivesTo_iff_prefB35 y _).mp ok
  exact (bits h (by omega)).trans (by simp [Rule30SpacingRenormalization.boundary,odd])

theorem odd_iff {y h : Nat} (odd : h % 2 = 1) (lt : y < 2^h)
    (live : SurvivesTo y h) : SurvivesTo y (h+1) ↔ readBit y h = true := by
  refine ⟨odd_read odd,fun bit => ?_⟩
  by_cases ok : SurvivesTo y (h+1)
  · exact ok
  have a := odd_read odd (rescue lt live ok)
  have flip := (trace_bit_depends_on_seed_bit h y lt).1.2.2.2
  unfold Rule30PeriodTwoWidth13.tr at flip
  unfold readBit at bit a
  rw [flip,bit] at a
  contradiction

theorem even_next {x k : Nat} (lt : x < 2^k) (even : k%2 = 0)
    (live : SurvivesTo (x+2^k) (k+1)) :
    SurvivesTo (x+2^k) (k+2) ↔ parity x k = readBit x (k+1) := by
  rw [odd_iff (by omega) (add_two_pow_mod_and_bits lt).1 live]
  exact (by decide : ∀ a b c : Bool, xor a b = (!c) → (b = true ↔ c = a))
    _ _ _ (next_diff lt)

theorem early_iff {x k : Nat} (hk : 6 ≤ k) (lt : x < 2^k)
    (live : SurvivesTo x (k+1)) :
    SurvivesTo (x+2^k) (k+2) ↔
      readBit x (k-6) = false ∧ parity x k = readBit x (k+1) := by
  have even (zero : readBit x (k-6) = false) : k%2 = 0 := by
    by_cases h : k%2 = 0
    · exact h
    have a := odd_read (h := k-6) (by omega) (survivesTo_mono (by omega) live)
    rw [zero] at a
    contradiction
  constructor
  · intro ok
    have prev := survivesTo_mono (show k+1 ≤ k+2 by omega) ok
    have z := (add_fork hk lt live).mp prev
    exact ⟨z,(even_next lt (even z) prev).mp ok⟩
  · rintro ⟨z,p⟩
    exact (even_next lt (even z) ((add_fork hk lt live).mpr z)).mpr p

/-- D is the first rejected tick. Early repairs and forced even repairs
must satisfy the parity test. An odd repair at D has no such obligation. -/
def Eligible (x D k : Nat) : Prop :=
  (k = D ∨ readBit x (k-6) = false) ∧
  (k%2 = 1 ∨ parity x k = readBit x (k+1))

theorem eligible_iff {x D k : Nat} (hk : 6 ≤ k) (lt : x < 2^k)
    (le : k ≤ D) (ok : SurvivesTo x D) (dead : ¬ SurvivesTo x (D+1)) :
    Eligible x D k ↔ SurvivesTo (x+2^k) (k+1) ∧
      (k%2 = 1 ∨ SurvivesTo (x+2^k) (k+2)) := by
  have first : SurvivesTo (x+2^k) (k+1) ↔ k = D ∨ readBit x (k-6) = false := by
    by_cases eq : k = D
    · subst k; simp [rescue lt ok dead]
    · simp [eq,add_fork hk lt (survivesTo_mono (by omega) ok)]
  unfold Eligible
  rw [← first]
  apply and_congr_right
  intro a
  by_cases odd : k%2 = 1
  · simp [odd]
  · rw [even_next lt (by omega) a]

def FilteredTransfer : Prop :=
  ∀ x D k : Nat, 43 ≤ popcount x → SurvivesTo x D → ¬ SurvivesTo x (D+1) →
    width x ≤ k → k ≤ D → Eligible x D k → ∃ B, ¬ SurvivesTo (x+2^k) B

theorem filtered_iff_mass : FilteredTransfer ↔ MassDiverges := by
  rw [← two_iff EarlyExit.no43, ← transfer_iff_two]
  constructor
  · intro test x D mass _ ok dead k lo hi live
    have lt := Nat.lt_of_lt_of_le (width_lt x) (Nat.pow_le_pow_right (by decide) lo)
    have hk : 6 ≤ k := by
      by_cases e : 6 ≤ k
      · exact e
      have small := Nat.lt_of_lt_of_le lt
        (Nat.pow_le_pow_right (by decide) (show k ≤ 6 by omega))
      have bound := (by decide +kernel : ∀ y : Nat, y < 64 → popcount y < 43) x small
      omega
    by_cases next : SurvivesTo (x+2^k) (k+2)
    · exact test x D k mass ok dead lo hi ((eligible_iff hk lt hi ok dead).mpr
        ⟨live,Or.inr next⟩)
    · exact ⟨_,next⟩
  · intro test x D k mass ok dead lo hi _
    by_cases live : SurvivesTo (x+2^k) (k+1)
    · exact test x D mass (survivesTo_mono (by omega) ok) ok dead k lo hi live
    · exact ⟨_,live⟩

theorem filtered_iff_signals : FilteredTransfer ↔ ∀ n, ∃ h, n ≤ h ∧ Signal h :=
  filtered_iff_mass.trans signals_iff_mass.symm

#print axioms next_diff
#print axioms early_iff
#print axioms eligible_iff
#print axioms filtered_iff_signals
end MassFrontier
