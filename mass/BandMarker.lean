import ClockMismatch
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier MixedClock ParallelTrace
namespace Continuation
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 8192

/-- Mark all positive offsets where a second head could begin. -/
def windows (x : Nat) := (List.range 19).map (fun j => x >>> (j+1))
def mask := 2^4860-1

theorem cert19 : FifthBand.band.all (fun x => decide (x<2^4860) &&
    FifthBand.band.all (fun z =>
      decide (z%2^19≠0 ∧ (x%2^19=z%2^19 → x=z)) &&
      ((mask &&& mismatches mask (windows x) z) == mask)))=true := by decide +kernel

theorem separate {x z p : Nat} (a : x∈FifthBand.band) (b : z∈FifthBand.band)
    (eq : (x >>> p)%2^19=z%2^19) : p=0 ∧ x=z := by
  have ok := List.all_eq_true.mp cert19 _ a
  rw [Bool.and_eq_true,decide_eq_true_eq] at ok
  have test := List.all_eq_true.mp ok.2 _ b
  rw [Bool.and_eq_true,decide_eq_true_eq] at test
  cases p with
  | zero => exact ⟨rfl,test.1.2 (by simpa using eq)⟩
  | succ i =>
    by_cases h : i<4860
    · have flag : mask.testBit i=true := by rw [mask,Nat.testBit_two_pow_sub_one];simp [h]
      have miss := matching flag (windows x) z (by
        intro j hj
        simp only [windows,List.length_map,List.length_range] at hj
        have e := congrArg (fun n : Nat => n.testBit j) eq
        simp only [Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and,Nat.testBit_shiftRight] at e
        simp only [windows,List.getElem_map,List.getElem_range,Nat.testBit_shiftRight]
        rw [show j+1+i=i+1+j by omega,e])
      have g := congrArg (fun n : Nat => n.testBit i) (eq_of_beq test.2)
      rw [Nat.testBit_and,flag,miss] at g
      exact False.elim (Bool.false_ne_true g)
    have r : x >>> (i+1)=0 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le ok.1 (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [r,Nat.zero_mod] at eq
    exact False.elim (test.1.1 eq.symm)

theorem decode {x z r s : Nat} (a : x >>> r∈FifthBand.band) (b : z >>> s∈FifthBand.band)
    (le : r≤s) (same : trace x (s+19)=trace z (s+19)) : r=s ∧ x=z := by
  have low := (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mp same
  have e : (x >>> r >>> (s-r))%2^19=(z >>> s)%2^19 := by
    rw [← Nat.shiftRight_add,Nat.add_sub_of_le le]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_shiftRight]
    by_cases h : i<19
    · have g := congrArg (fun n : Nat => n.testBit (s+i)) low
      simp only [Nat.testBit_mod_two_pow,decide_eq_true (by omega : s+i<s+19),Bool.true_and] at g
      rw [g]
    simp [h]
  obtain ⟨p,top⟩ := separate a b e
  have eq : r=s := by omega
  subst r
  refine ⟨rfl,?_⟩
  have f : x%2^s=z%2^s := by
    have dvd := Nat.pow_dvd_pow 2 (by omega : s≤s+19)
    rw [← Nat.mod_mod_of_dvd _ dvd,low,Nat.mod_mod_of_dvd _ dvd]
  exact (Repeat84.split x s).trans (by rw [f,top];exact (Repeat84.split z s).symm)

theorem sharp19 : ∃ x z, x >>> 0∈FifthBand.band ∧ z >>> 2422∈FifthBand.band ∧
    trace x (2422+18)=trace z (2422+18) ∧ trace x (2422+19)≠trace z (2422+19) := by
  let x := FifthBand.band[13]!
  let z := Repeat84.join 2422 (x%2^2422) FifthBand.band[11]!
  have a : x >>> 0∈FifthBand.band := by decide +kernel
  have b : z >>> 2422∈FifthBand.band := by decide +kernel
  refine ⟨x,z,a,b,?_,fun h => (by decide : 0≠2422) (decode a b (by decide) h).1⟩
  apply (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mpr
  decide +kernel
#print axioms decode
#print axioms sharp19
end Continuation
