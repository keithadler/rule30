import RepeatDeadline
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins Frame80 PhaseStep MassFrontier
namespace Repeat84
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 2048
theorem six_sharp : ∃ y, NewCase 1357 PhaseCone.h y ∧
    Pattern y 1177 ∧ SurvivesTo y 1182 ∧ ¬SurvivesTo y 1183 := by
  obtain ⟨y,pref,edge,a,_,dead⟩ := realized 1357 (by decide) (by decide)
  change Pattern y 1177 at pref
  change y >>> 1177 = _ at edge
  refine ⟨y,a,pref,?_,dead⟩
  have low := unique_prefix (m:=0) (r:=75) (by decide) pref
  have small : seed 0 75 < 2^1177 := size 0 75
  change y % 2^1177 = seed 0 75 % 2^1177 at low
  rw [Nat.mod_eq_of_lt small] at low
  have gap : y%2^1182 = y%2^1177 := by
    have eq : y/2^1177 = PhaseCone.h*2^81 := by rwa [Nat.shiftRight_eq_div_pow] at edge
    rw [show 1182=1177+5 by decide,Nat.pow_add,Nat.mod_mul,eq,
      show PhaseCone.h * 2^81 % 2^5=0 by decide +kernel,Nat.mul_zero,Nat.add_zero]
  rw [← survivesTo_mod_pow2,gap,low]
  decide +kernel
#print axioms six_sharp
end Repeat84
