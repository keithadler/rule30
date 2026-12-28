import FourTriples
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Frame80 MixedClock
namespace PackedHeads
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
private theorem range264 : Absent 181 158 165 pre 106 := by
  apply branch
  all_goals apply branch
  all_goals apply branch
  all_goals apply branch
  all_goals apply branch
  all_goals exact certified (by decide +kernel)

theorem through264 {k h : Nat} (lo : 233≤k) (hi : k≤264) (rep : h∈reps) :
    ClearAt k h code 181 := by
  by_cases e : k≤256
  · intro y nz width head low live
    exact through256 lo e rep y nz width head low (survivesTo_mono (by decide) live)
  exact clear (by decide) range264 (by omega) (by omega) rep

theorem screens (a : Nat) : ScreenAt a 257 181 ∧ ScreenAt a 258 181 := by
  constructor <;> intro d bound _ h mem y row <;>
    exact Or.inl (through264 (by omega) (by omega) mem y row.2.1 row.2.2.1 row.2.2.2.2 row.2.2.2.1)
#print axioms through264
#print axioms screens
end PackedHeads
