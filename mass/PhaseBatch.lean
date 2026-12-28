import PhaseCover
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30PackedReconstruction MassFrontier
namespace Frame80

def checkedPair (q : Nat) := (acceptRestWords true 0 (q-75)).all fun w =>
  let a := Cut124.unpack q 0 (pack (pre ++ w))
  reps.all fun h => !(accept (trace (a+2^q*h) 142))

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem row126 : checkedPair 126 = true := by decide +kernel
theorem row127 : checkedPair 127 = true := by decide +kernel
theorem row128 : checkedPair 128 = true := by decide +kernel
theorem row129 : checkedPair 129 = true := by decide +kernel
theorem row130 : checkedPair 130 = true := by decide +kernel
theorem row131 : checkedPair 131 = true := by decide +kernel
theorem row132 : checkedPair 132 = true := by decide +kernel
theorem row133 : checkedPair 133 = true := by decide +kernel
theorem batch : (List.range 8).all (fun i => checkedPair (126+i)) = true := by
  rw [List.all_eq_true]
  intro i hi
  have h := List.mem_range.mp hi
  have c : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row126
  · exact row127
  · exact row128
  · exact row129
  · exact row130
  · exact row131
  · exact row132
  · exact row133

theorem both {k h : Nat} (lo : 225≤k) (hi : k≤232) (rep : h∈reps) :
    ClearAt k h code 142 := by
  intro y _ _ head low survive
  let q := k-99
  have lim : 126≤q ∧ q≤133 := by unfold q; omega
  have c : checkedPair q=true := by
    have a := List.all_eq_true.mp batch (q-126) (List.mem_range.mpr (by omega))
    rwa [show 126+(q-126)=q by omega] at a
  have live := survivesTo_mono (show q≤142 by omega) survive
  have init : trace y 75 = pre := by
    have e : trace y 80 = trace code 80 :=
      (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mpr low
    rw [← trace_take y 75 80 (by decide),e]
    decide +kernel
  have eq : trace y q = pre ++ trace (iter F 75 y) (q-75) := by
    rw [← init,← trace_add,show 75+(q-75)=q by omega]
  have rest : acceptRest true 0 (trace (iter F 75 y) (q-75)) = true := by
    unfold SurvivesTo at live
    rw [eq] at live
    exact live
  have mem := (mem_acceptRestWords_iff _ true 0 (by decide) _).mpr
    ⟨trace_length _ _,rest⟩
  have cp := List.all_eq_true.mp c _ mem
  have bad := List.all_eq_true.mp cp _ rep
  change y >>> q = h at head
  rw [← eq,Cut124.unpack_trace,← head,Nat.shiftRight_eq_div_pow,Nat.mod_add_div] at bad
  unfold SurvivesTo at survive
  simp [survive] at bad

theorem concrete {b : Nat} (range : b=225 ∨ b=226) : Cover b 374 := by
  intro d le _ h mem
  exact ⟨0,code,142,by decide +kernel,by omega,both (by omega) (by omega) mem⟩
#print axioms concrete
end Frame80
