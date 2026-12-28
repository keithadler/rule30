import Screen264
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Frame80 MixedClock
namespace PackedHeads
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

private theorem range272 : Absent 192 166 173 pre 117 := by
  apply branch
  all_goals apply branch
  all_goals apply branch
  all_goals apply branch
  all_goals apply branch
  all_goals apply branch
  all_goals exact certified (by decide +kernel)

theorem through272 {k h : Nat} (lo : 233≤k) (hi : k≤272) (rep : h∈reps) :
    ClearAt k h code 192 := by
  by_cases e : k≤264
  · intro y nz width head low live
    exact through264 lo e rep y nz width head low (survivesTo_mono (by decide) live)
  exact clear (by decide) range272 (by omega) (by omega) rep

theorem screens272 (a : Nat) : ScreenAt a 265 192 ∧ ScreenAt a 266 192 := by
  constructor <;> intro d bound _ h mem y row <;>
    exact Or.inl (through272 (by omega) (by omega) mem y row.2.1 row.2.2.1 row.2.2.2.2 row.2.2.2.1)

#print axioms through272
#print axioms screens272
end PackedHeads
