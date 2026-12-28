import HeadSmall
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Frame80 MassFrontier Repeat84
namespace HeadOrbit

theorem uniform {q y : Nat} (wide : 158≤q) (head : y >>> q ∈ reps)
    (p : Pattern y q) : ¬SurvivesTo y (q+19) := by
  by_cases hi : 1102≤q
  · exact deadline hi head p
  have eq : y%2^q = seed 0 0 % 2^q := by
    apply (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mp
    apply List.ext_getElem
    · rw [trace_length,trace_length]
    intro i a _
    rw [trace_length] at a
    rw [trace_getElem _ _ _ a,trace_getElem _ _ _ a]
    by_cases e : i<74
    · exact read_congr (p.1.trans (low80 0 0).symm) i (by omega)
    rw [show i=74+(i-74) by omega,iter_F_add,iter_F_add]
    exact (p.2 _ (by omega)).trans (clock_read 0 0 _ (by decide) (by omega)).symm
  have chk := List.all_eq_true.mp (batches ((q-158)/16) (by omega)) ((q-158)%16)
    (List.mem_range.mpr (by omega))
  rw [show 158+16*((q-158)/16)+(q-158)%16=q by omega] at chk
  have bad := List.all_eq_true.mp chk _ head
  rw [← eq,← Repeat84.split] at bad
  simp only [Bool.not_eq_true'] at bad
  exact fun ok => Bool.false_ne_true (bad.symm.trans ok)
theorem earlyDeviation {k h y : Nat} (wide : 257≤k) (head : h∈reps)
    (row : PhaseStep.Row k h y) (live : SurvivesTo y (k-80)) :
    ∃ i, i<k-173 ∧ readBit (iter F 74 y) i ≠ clock i := by
  apply Classical.byContradiction
  intro none
  apply uniform (q:=k-99) (y:=y) (by omega) (by rw [row.2.2.2.2]; exact head)
    ⟨row.2.2.2.1,fun i lt => Classical.byContradiction fun ne => none ⟨i,by omega,ne⟩⟩
  rwa [show k-99+19=k-80 by omega]
#print axioms uniform
#print axioms earlyDeviation
end HeadOrbit
