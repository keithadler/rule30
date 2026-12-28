import Triple
open Ruliology.CellularAutomata.Rule30ZeroCoastBridge
namespace MassFrontier

def parent220 : Nat := 928121279848710723861695298175957314480152154621401065197332824406

set_option maxRecDepth 10000 in
theorem delay220 :
    SwitchParent parent220 220 220 ∧ parent220 % 2^38 = 206638645590 ∧
    SurvivesTo (parent220+2^220) 247 ∧ ¬ SurvivesTo (parent220+2^220) 248 := by
  have small : parent220 < 2^220 := by decide +kernel
  have prev : SurvivesTo parent220 220 := by decide +kernel
  have dead : ¬ SurvivesTo parent220 221 := by decide +kernel
  have longRun : SurvivesTo (parent220+2^220) 247 := by decide +kernel
  have test := (eligible_iff (by decide : 6 ≤ 220) small (Nat.le_refl _) prev dead).mpr
    ⟨survivesTo_mono (by decide) longRun,Or.inr (survivesTo_mono (by decide) longRun)⟩
  exact ⟨⟨by decide,small,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide,prev,dead,test⟩,by decide +kernel,longRun,by decide +kernel⟩

#print axioms delay220
end MassFrontier
