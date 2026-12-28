import Drop
import Exact
open Ruliology.CellularAutomata.Rule30ZeroCoastBridge
namespace MassFrontier

theorem no_signal105 : ¬ Signal 105 := by
  intro s
  have e := (signal_iff (by decide : 6 ≤ 105)).mp s
  have := (Plateau.schedule (by decide : 102 ≤ 105) (by decide)).mp e
  omega

/-- At 107 deletion works without a mass increase on the next step.
Only one of the tied minima fails. -/
theorem remove107 :
    let x := 793529923180978236193646670102
    SurvivesTo x 107 ∧ popcount x = mu 107 ∧ ¬ SurvivesTo x 108 ∧
      SurvivesTo (x + 2^107) 108 ∧ mu 107 = mu 108 := by
  intro x
  have m := Plateau.mass38 (by decide : 102 ≤ 107) (by decide)
  have m' := Plateau.mass38 (by decide : 102 ≤ 108) (by decide)
  have ok : SurvivesTo (x+2^107) 108 := by unfold x; decide +kernel
  have d := direct (by decide : 6 ≤ 107) (by unfold x; decide) ok
    (by rw [m]; unfold x; decide +kernel) (by unfold x; decide +kernel)
  exact ⟨d.1,d.2.1,d.2.2,ok,by omega⟩

#print axioms no_signal105
#print axioms remove107
end MassFrontier
