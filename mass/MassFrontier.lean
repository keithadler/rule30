import Ruliology.CellularAutomata.Rule30ZeroCoastBridge
import Ruliology.CellularAutomata.Rule30PackedReconstruction

/-! Exact minimum-mass tests for the official B35 language.
No right-half realizability or additional gap exclusions are assumed. -/
open Ruliology.CellularAutomata
open Rule30ZeroBoundary Rule30ZeroBoundary.IntegerForm
open Rule30ZeroCoastBridge Rule30PackedReconstruction

namespace MassFrontier

def pack : List Bool → Nat
  | [] => 0
  | b :: bs => (pack bs <<< 1) ||| b.toNat

theorem packed_bit (w : List Bool) (t : Nat) (ht : t < w.length) :
    (pack w).testBit t = w[t] := by
  induction w generalizing t with
  | nil => simp at ht
  | cons b bs ih =>
    cases t with
    | zero => cases b <;> simp [pack]
    | succ t =>
      have h : b.toNat.testBit (t+1) = false := by
        apply Nat.testBit_lt_two_pow
        have := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ t+1 by omega)
        cases b <;> simp <;> omega
      rw [pack, Nat.testBit_or, h, Bool.or_false, Nat.testBit_shiftLeft]
      simpa using ih t (by simpa using ht)

def weight : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, a, b => (b % 2) + weight n b ((b >>> 1) ^^^ (b ||| a))

theorem weight_last (n a b : Nat) :
    weight (n+1) a b = weight n a b + (advance n a b).2 % 2 := by
  induction n generalizing a b with
  | zero => simp [weight, advance_zero]
  | succ n ih =>
    conv => rhs; lhs; rw [weight]
    rw [weight, ih, advance_succ, Nat.add_assoc]

theorem exact_weight (y H : Nat) :
    weight H 0 (pack (trace y H)) = popcount (y % 2^H) := by
  let B := pack (trace y H)
  have hb : ∀ t, t < H → B.testBit t = zrow (rowOfNat y) t 1 := by
    intro t ht
    exact (packed_bit (trace y H) t (by rwa [trace_length])).trans
      ((trace_getElem y H t ht).trans (zrow_rowOfNat_col1 y t).symm)
  suffices h : ∀ n, n ≤ H → weight n 0 B = popcount (y % 2^n) from h H (by omega)
  intro n hn
  induction n with
  | zero => simp [weight, Nat.mod_one, popcount_zero]
  | succ n ih =>
    rw [weight_last, ih (by omega), popcount_mod_pow2_succ]
    have he := (packed_sound B H _ hb n 0 (by omega)).2
    rw [← history_eq_recon, zrow_rowOfNat] at he
    change (advance n 0 B).2.testBit 0 = y.testBit n at he
    rw [← he]
    simp only [Nat.testBit_zero, decide_eq_true_eq]
    have := Nat.mod_lt (advance n 0 B).2 (by decide : 0 < 2)
    split <;> omega

def check (m h : Nat) : Bool :=
  (acceptedWords h).all (fun w => decide (m < weight h 0 (pack w)))

theorem check_iff (m h : Nat) : check m h = true ↔ NoMass m h := by
  rw [check, List.all_eq_true]
  constructor
  · intro test y hy hs
    have hw := test (trace y h) ((mem_acceptedWords_iff _ _).mpr ⟨trace_length y h,hs⟩)
    simp only [decide_eq_true_eq, exact_weight] at hw
    exact Nat.not_lt_of_ge (Nat.le_trans (popcount_mod_pow2_le y h) hy) hw
  · intro no w hw
    obtain ⟨len,ok⟩ := (mem_acceptedWords_iff h w).mp hw
    obtain ⟨lt,tr⟩ := seedOfTrace_spec w
    rw [len] at lt tr
    have hs : SurvivesTo (seedOfTrace w) h := by unfold SurvivesTo; rwa [tr]
    have hm : m < popcount (seedOfTrace w) := Nat.lt_of_not_ge (fun le => no _ le hs)
    have he := exact_weight (seedOfTrace w) h
    rw [tr, Nat.mod_eq_of_lt lt] at he
    simp only [decide_eq_true_eq, he, hm]

end MassFrontier

namespace MassFrontier
set_option maxRecDepth 1000000 in
theorem no25 : NoMass 25 72 := (check_iff _ _).mp (by decide +kernel)

theorem sharp25 : ¬ NoMass 25 71 := by
  intro bad
  exact bad 23076976390946193750 (by decide +kernel) (by decide +kernel)

#print axioms no25
#print axioms sharp25
end MassFrontier

namespace MassFrontier
def block (p : List Bool) (k : Nat) : Prop :=
  ((acceptRestWords true 0 k).all
    (fun w => decide (36 < weight 100 0 (pack (p ++ w))))) = true

instance (p k) : Decidable (block p k) := by unfold block; infer_instance

def long : List Bool := [true,true,true,true,true,true,true,true,true,false]
def short : List Bool := [true,true,true,true,true,false]

theorem split_block (p : List Bool) (k : Nat)
    (a : block (p ++ long) k) (b : block (p ++ short) (k+4)) :
    block p (k+10) := by
  simp only [block, long, short, List.append_assoc, List.cons_append, List.nil_append,
    acceptRestWords, List.all_map, List.all_append, Bool.and_eq_true, Function.comp_def] at *
  exact ⟨a,b⟩

-- Partition the search so each kernel computation has bounded memory.
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
theorem no36 : NoMass 36 100 := by
  apply (check_iff _ _).mp
  simp only [check, acceptedWords, List.all_map, Function.comp_def]
  change block [false] 99
  apply split_block
  all_goals apply split_block
  all_goals apply split_block
  all_goals apply split_block
  all_goals decide +kernel

theorem sharp36 : ¬ NoMass 36 99 := by
  intro bad
  exact bad 41648100009900511353597886806 (by decide +kernel) (by decide +kernel)

#print axioms no36
#print axioms sharp36
end MassFrontier

namespace MassFrontier
theorem threshold {m k : Nat} (upper : NoMass m (k+1)) (lower : ¬NoMass m k)
    (h : Nat) : NoMass m h ↔ k+1 ≤ h := by
  constructor
  · intro kill
    exact Nat.lt_of_not_ge fun le => lower (noMass_mono (Nat.le_refl m) le kill)
  · exact fun le => noMass_mono (Nat.le_refl m) le upper

theorem exact25 (h : Nat) : NoMass 25 h ↔ 72 ≤ h :=
  threshold no25 sharp25 h

theorem exact36 (h : Nat) : NoMass 36 h ↔ 100 ≤ h :=
  threshold no36 sharp36 h

#print axioms exact25
#print axioms exact36
end MassFrontier
