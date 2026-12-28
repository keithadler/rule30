import PhaseStep
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Frame80 HeadBand Rule30LateTwins MassFrontier Adjacent History
namespace PhaseStep

instance (k h x : Nat) : Decidable (Row k h x) := by unfold Row; infer_instance
def linked (k h y x : Nat) : Prop :=
  Row k h x ∧ SurvivesTo x 115 ∧ iter F 106 x = iter F 98 y
instance (k h y x : Nat) : Decidable (linked k h y x) := by unfold linked; infer_instance

def candidates (k y : Nat) := (acceptRestWords true 0 31).map fun w =>
  Cut124.unpack (k+1) 0 (pack ((pre ++ w) ++ trace (iter F 98 y) (k+1-106)))

def found (k h y : Nat) := (candidates k y).any fun x => decide (linked k h y x)
theorem count (k y : Nat) : (candidates k y).length = 13 := by
  rw [candidates,List.length_map]; decide +kernel

theorem exact_search {k h y : Nat} (big : 105 ≤ k) :
    found k h y = true ↔ ∃ x, linked k h y x := by
  rw [found,List.any_eq_true]
  constructor
  · rintro ⟨x,_,e⟩; exact ⟨x,of_decide_eq_true e⟩
  · rintro ⟨x,a⟩
    obtain ⟨row,ok,meet⟩ := a
    refine ⟨x,List.mem_map.mpr ?_,decide_eq_true ⟨row,ok,meet⟩⟩
    have head : trace x 75 = pre := by
      have e : trace x 80 = trace code 80 :=
        (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mpr row.2.2.2.1
      rw [← trace_take x 75 80 (by decide),e]
      decide +kernel
    have eq : trace x 106 = pre ++ trace (iter F 75 x) 31 := by rw [← head,← trace_add]
    have rest : acceptRest true 0 (trace (iter F 75 x) 31) = true := by
      have live := survivesTo_mono (show 106 ≤ 115 by decide) ok
      unfold SurvivesTo at live
      rw [eq] at live
      exact live
    refine ⟨_,(mem_acceptRestWords_iff _ true 0 (by decide) _).mpr ⟨trace_length _ _,rest⟩,?_⟩
    rw [← eq,← meet,← trace_add,show 106+(k+1-106)=k+1 by omega,
      Cut124.unpack_trace,Nat.mod_eq_of_lt row.1]

theorem carries {k h y : Nat} (big : 105 ≤ k) (f : found k h y = true)
    (live : Immortal y) : ∃ x, Row k h x ∧ Immortal x := by
  obtain ⟨x,row,s,e⟩ := (exact_search big).mp f
  exact ⟨x,row,fun H => survivesTo_mono (show H ≤ 106+H by omega) (inherit s e (live _))⟩

#print axioms exact_search
#print axioms carries
end PhaseStep
