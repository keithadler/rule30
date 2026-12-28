import Cut124
import Deadlines
open Ruliology.CellularAutomata
open Rule30ZeroBoundary Rule30ZeroBoundary.IntegerForm
open Rule30ZeroCoastBridge Rule30PackedReconstruction MassFrontier
namespace Cut124

theorem unpack_last (n a b : Nat) :
    unpack (n+1) a b = unpack n a b + 2^n * ((advance n a b).2 % 2) := by
  induction n generalizing a b with
  | zero => simp [unpack, advance_zero]
  | succ n ih =>
    conv => lhs; rw [unpack,ih]
    conv => rhs; lhs; rw [unpack]
    rw [advance_succ,Nat.pow_succ,Nat.mul_comm (2^n) 2,Nat.mul_add,Nat.mul_assoc 2,
      Nat.add_assoc]

theorem unpack_trace (y H : Nat) :
    unpack H 0 (pack (trace y H)) = y % 2^H := by
  let B := pack (trace y H)
  have hb : ∀ t, t < H → B.testBit t = zrow (rowOfNat y) t 1 := by
    intro t ht
    exact (packed_bit (trace y H) t (by rwa [trace_length])).trans
      ((trace_getElem y H t ht).trans (zrow_rowOfNat_col1 y t).symm)
  suffices h : ∀ n, n ≤ H → unpack n 0 B = y % 2^n from h H (by omega)
  intro n hn
  induction n with
  | zero => simp [unpack,Nat.mod_one]
  | succ n ih =>
    rw [unpack_last,ih (by omega)]
    have he := (packed_sound B H _ hb n 0 (by omega)).2
    rw [← history_eq_recon, zrow_rowOfNat] at he
    change (advance n 0 B).2.testBit 0 = y.testBit n at he
    have bit : (y >>> n).testBit 0 = y.testBit n := by simp
    rw [← bit,Nat.testBit_zero,Nat.testBit_zero,Nat.shiftRight_eq_div_pow] at he
    have h := Bool.eq_iff_iff.mp he
    simp only [decide_eq_true_eq] at h
    rw [Nat.pow_succ,Nat.mod_mul]
    congr 2
    omega

theorem cutoff (x : Nat) (lt : x < 2^124) (low : x % 65536 = 33110) :
    ¬ SurvivesTo x (if x >>> 121 = 6 then 138 else 141) := by
  intro survive
  have live := survivesTo_mono (show 124 ≤ (if x >>> 121 = 6 then 138 else 141)
    by split <;> decide) survive
  have pre : trace x 11 = [false] ++ long := by
    have e : trace x 16 = trace 33110 16 :=
      (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mpr low
    rw [← trace_take x 11 16 (by decide),e]
    rfl
  have eq : trace x 124 = ([false] ++ long) ++ trace (iter F 11 x) 113 := by
    rw [← pre,← trace_add]
  have good : acceptRest true 0 (trace (iter F 11 x) 113) = true := by
    unfold SurvivesTo at live
    rw [eq] at live
    exact live
  have mem := (mem_acceptRestWords_iff 113 true 0 (by decide) _).mpr
    ⟨trace_length _ _,good⟩
  have h := List.all_eq_true.mp checked _ mem
  rw [← eq,test,unpack_trace,Nat.mod_eq_of_lt lt] at h
  unfold SurvivesTo at survive
  split at survive <;> rename_i a <;> simp [a,survive] at h

set_option maxRecDepth 4096 in
theorem bound123 (x : Nat) (p : SwitchParent x 123 123) :
    ¬ SurvivesTo (x+2^123) 138 := by
  obtain ⟨_,lt,a,b,low,_⟩ := p
  obtain ⟨hi,modEq,_,_⟩ := add_two_pow_mod_and_bits lt
  have c : (x+2^123) % 65536 = 33110 := by
    rw [Nat.add_mod,low,show (2:Nat)^123 % 65536 = 0 by decide +kernel]
  have shift : (x+2^123) >>> 121 = 6 := by
    change x.testBit 122 = true at a
    change x.testBit 121 = false at b
    have e : (x >>> 121).testBit 0 = false := by rw [Nat.testBit_shiftRight]; exact b
    rw [Nat.testBit_zero,Nat.shiftRight_eq_div_pow] at e
    have ge := Nat.ge_two_pow_of_testBit a
    rw [Nat.shiftRight_eq_div_pow]
    simp only [decide_eq_false_iff_not] at e
    omega
  have h := cutoff _ hi c
  rwa [shift,ite_eq_left rfl] at h

theorem sharp : SurvivesTo 9371393899965146395192237560554291542 140 ∧
    9371393899965146395192237560554291542 < 2^124 ∧
    9371393899965146395192237560554291542 % 65536 = 33110 := by decide +kernel

theorem first_124 (k : Nat) (hi : k ≤ 123) : cleared k 141 := by
  intro x lt p survive
  have low : (x+2^k) % 65536 = 33110 := by
    have dvd : 65536 ∣ 2^k := Nat.pow_dvd_pow 2 p.1
    rw [Nat.add_mod,p.2.2.2.2.1,Nat.mod_eq_zero_of_dvd dvd]
  have small := Nat.lt_of_lt_of_le (add_two_pow_mod_and_bits lt).1
    (Nat.pow_le_pow_right (by decide) (by omega : k+1 ≤ 124))
  exact cutoff _ small low (survivesTo_mono (by split <;> decide) survive)

theorem sharp123 : cleared 123 138 ∧ ¬ cleared 123 137 := by
  refine ⟨fun x _ p => bound123 x p,?_⟩
  intro kill
  exact kill _ delay123.1.2.1 delay123.1 delay123.2.1

#print axioms first_124
#print axioms sharp123
#print axioms cutoff
#print axioms bound123
#print axioms sharp
end Cut124
