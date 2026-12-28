import PhaseLinks
import PhasePropagation
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Frame80 HeadBand Rule30LateTwins MassFrontier Adjacent History
namespace PhaseStep
theorem forced_match {k h y : Nat} (big : 1210 ≤ k) (row : Row (k+8) h y)
    (band : Deep (k+8) y) (s : SurvivesTo y 107) : found k h y = true := by
  obtain ⟨x,p,t,e⟩ := descend (r := 1) big (by decide) row band s (by decide)
  exact (exact_search (by omega)).mpr ⟨x,p,t,e⟩

def NewCase (k h y : Nat) := Row k h y ∧ found (k-8) h y = false ∧
  (1218 ≤ k → ¬ Deep k y)

end PhaseStep
