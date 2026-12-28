import PackedCover
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Frame80
namespace PackedHeads
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
theorem first : Absent 151 134 141 pre 76 := certified (by decide +kernel)
theorem second : Absent 174 142 157 pre 99 := by
  apply branch
  all_goals apply branch
  all_goals apply branch
  all_goals apply branch
  all_goals exact certified (by decide +kernel)

theorem through256 {k h : Nat} (lo : 233≤k) (hi : k≤256) (rep : h∈reps) :
    ClearAt k h code 174 := by
  by_cases e : k≤240
  · intro y nz width head low live
    exact clear (by decide) first (k:=k) (by omega) (by omega) rep y nz width head low
      (survivesTo_mono (by decide) live)
  exact clear (by decide) second (by omega) (by omega) rep
#print axioms through256
end PackedHeads
