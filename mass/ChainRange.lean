import ChainPrefix
import Frontier265
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Frame80 PackedHeads
namespace ChainPrefix
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
theorem screen : Absent 232 166 218 start 97 := by
  apply branch
  all_goals apply branch
  all_goals apply branch
  all_goals apply branch
  all_goals exact certified (by decide +kernel)

theorem through317 {k h x : Nat} (l : 265≤k) (r : k≤317)
    (head : h∈reps) (top : x >>> (k-99)=h) (pre : trace x 135=start) :
    ¬SurvivesTo x 232 := by
  intro live
  have e : trace x 232=start++trace (iter F 135 x) 97 := by
    rw [← pre,← trace_add]
  have rest : acceptRest true 0 (trace (iter F 135 x) 97) = true := by
    unfold SurvivesTo at live
    rw [e] at live
    exact live
  have mem := (mem_acceptRestWords_iff _ true 0 (by decide) _).mpr
    ⟨trace_length _ _,rest⟩
  exact screen x (k-99) (by omega) (by omega) (by rw [top]; exact head) _ mem e
theorem sharp : ∃ x, x >>> (317-99) ∈ reps ∧ trace x 135=start ∧
    SurvivesTo x 231 ∧ ¬SurvivesTo x 232 := by
  refine ⟨463937584321906230816691117949529528730655245092091898336982008379247405881675400667046210404694,?_⟩
  decide +kernel
#print axioms through317
#print axioms sharp
end ChainPrefix
