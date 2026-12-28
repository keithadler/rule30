import PackedRange
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Frame80 PhaseStep
namespace PackedHeads

theorem sharp : ∃ h y, h∈reps ∧ Row 248 h y ∧ SurvivesTo y 173 ∧ ¬SurvivesTo y 174 := by
  refine ⟨1101337690433202424432760815348,
    785940838780449432691846619936617449050197488073899425347563885272907088214,?_⟩
  unfold Row
  decide +kernel
#print axioms sharp
end PackedHeads
