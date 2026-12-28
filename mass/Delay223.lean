import Triple
open Ruliology.CellularAutomata.Rule30ZeroCoastBridge
namespace MassFrontier

def parent223 : Nat := 9874335855503606466606429744202915965068520218749626000870127665494

set_option maxRecDepth 10000 in
theorem delay223 :
    SwitchParent parent223 223 223 ∧ parent223 % 2^16 = 33110 ∧
    SurvivesTo (parent223+2^223) 255 ∧ ¬ SurvivesTo (parent223+2^223) 256 := by
  have small : parent223 < 2^223 := by decide +kernel
  have prev : SurvivesTo parent223 223 := by decide +kernel
  have dead : ¬ SurvivesTo parent223 224 := by decide +kernel
  have longRun : SurvivesTo (parent223+2^223) 255 := by decide +kernel
  have test := (eligible_iff (by decide : 6 ≤ 223) small (Nat.le_refl _) prev dead).mpr
    ⟨survivesTo_mono (by decide) longRun,Or.inr (survivesTo_mono (by decide) longRun)⟩
  exact ⟨⟨by decide,small,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide,prev,dead,test⟩,by decide +kernel,longRun,by decide +kernel⟩

#print axioms delay223
end MassFrontier
