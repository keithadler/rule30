import Screen264
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Frame80 MixedClock
namespace PackedHeads
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem sharp272 : ∃ h y, h∈reps ∧ PhaseStep.Row 272 h y ∧ SurvivesTo y 191 ∧ ¬SurvivesTo y 192 := by
  refine ⟨992145261121046494135603373358,
    11878579598118958436509338892793433359716678911511120828843188240252660574144397654,?_⟩
  unfold PhaseStep.Row
  decide +kernel

#print axioms sharp272
end PackedHeads
