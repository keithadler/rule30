import Frame80
open Ruliology.CellularAutomata Rule30ZeroBoundary Rule30ZeroBoundary.IntegerForm
open Rule30ZeroCoastBridge Rule30PackedReconstruction MassFrontier HeadBand
namespace Frame80

def code := 593562502978903736287574
def pre := trace code 75

def reject (q a : Nat) := s100.all fun h => !(accept (trace (a + 2^q*h) 230))

def check (q : Nat) : Bool :=
  if q ≤ 80 then reject q (code % 2^q)
  else (acceptRestWords true 0 (q-75)).all fun w =>
    reject q (Cut124.unpack q 0 (pack (pre ++ w)))

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem checks : (List.range 112).all check = true := by decide +kernel

theorem bound {q y : Nat} (small : q < 112) (lo : y%2^80 = code)
    (hi : y >>> q ∈ s100) : ¬ SurvivesTo y 230 := by
  intro survive
  have c := List.all_eq_true.mp checks q (List.mem_range.mpr small)
  have good : reject q (y%2^q) = true := by
    unfold check at c
    split at c
    · rename_i h
      rw [← lo,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h)] at c
      exact c
    have live := survivesTo_mono (show q≤230 by omega) survive
    have head : trace y 75 = pre := by
      have e : trace y 80 = trace code 80 :=
        (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mpr lo
      rw [← trace_take y 75 80 (by decide),e]
      decide +kernel
    have eq : trace y q = pre ++ trace (iter F 75 y) (q-75) := by
      rw [← head,← trace_add,show 75+(q-75)=q by omega]
    have rest : acceptRest true 0 (trace (iter F 75 y) (q-75)) = true := by
      unfold SurvivesTo at live
      rw [eq] at live
      exact live
    have mem := (mem_acceptRestWords_iff _ true 0 (by decide) _).mpr
      ⟨trace_length _ _,rest⟩
    have e := List.all_eq_true.mp c _ mem
    rw [← eq,Cut124.unpack_trace] at e
    exact e
  have bad := List.all_eq_true.mp good _ hi
  rw [Nat.shiftRight_eq_div_pow,Nat.mod_add_div] at bad
  unfold SurvivesTo at survive
  simp [survive] at bad
#print axioms bound
end Frame80
