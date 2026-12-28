import EndpointTest
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins Repeat84 MixedClock
namespace WaveReturn
set_option maxHeartbeats 3000000

theorem add (f : Nat → Nat) (a b x : Nat) : iter f (a+b) x=iter f b (iter f a x) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ,iter,iter,ih]

theorem splitNext {x y k : Nat} (h : SplitAt x y k) : SplitAt (next x) (next y) k := by
  refine ⟨next_congr h.1,?_⟩
  have high (a : Nat) : rep wave 2 a >>> 168=a := by
    rw [show 168=84+84 by decide,Nat.shiftRight_add,rep,drop _ _ _ (by decide : wave<2^84),
      rep,drop _ _ _ (by decide : wave<2^84)]
    rfl
  have diff : (rep wave 2 x).testBit (168+k) ≠ (rep wave 2 y).testBit (168+k) := by
    rw [← Nat.testBit_shiftRight,← Nat.testBit_shiftRight,high,high]
    exact h.2
  have low := rep_congr wave x y 2 k h.1
  have r := ((inward_distinction_wavefront_and_first_trace_diff _ _ (168+k) low diff).1 84 (by omega)).2
  have aux (a : Nat) : (iter F 84 (rep wave 2 a)).testBit (168+k-84)=(next a).testBit k := by
    have sh := iter_F_shiftRight (rep wave 2 a) 0 84
    simp only [Nat.zero_add,Nat.shiftRight_zero] at sh
    rw [show 168+k-84=84+k by omega,← Nat.testBit_shiftRight,sh]
    rfl
  rw [aux,aux] at r
  exact fun e => (show ∀ b : Bool, b≠(!b) by decide) _ (e.symm.trans r)

theorem runSplit {x y k : Nat} (h : SplitAt x y k) (n : Nat) :
    SplitAt (iter next n x) (iter next n y) k := by
  induction n with
  | zero => exact h
  | succ n ih => exact splitNext ih

theorem runCongr {x y k : Nat} (h : x%2^k=y%2^k) (n : Nat) :
    iter next n x%2^k=iter next n y%2^k := by
  induction n with
  | zero => exact h
  | succ n ih => exact next_congr ih

private theorem extend {x y k : Nat} (h : x%2^k=y%2^k) (e : x.testBit k=y.testBit k) :
    x%2^(k+1)=y%2^(k+1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases lt : j<k
  · have z := congrArg (fun a : Nat => a.testBit j) h
    simp only [Nat.testBit_mod_two_pow,decide_eq_true lt,Bool.true_and] at z
    rw [z]
  by_cases eq : j=k
  · subst j; rw [e]
  simp [show ¬j<k+1 by omega]

/-- Doubling the iteration count recovers one more bit uniformly in x. -/
theorem period (k x : Nat) : iter next (2^k) x % 2^k=x%2^k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    let n := 2^k
    let y := iter next n x
    have e : y%2^k=x%2^k := ih
    conv => lhs; arg 1; rw [Nat.pow_succ,Nat.mul_two,add]
    change iter next n y%2^(k+1)=x%2^(k+1)
    by_cases a : y.testBit k=x.testBit k
    · have eq := extend e a
      exact (runCongr eq n).trans eq
    have d := runSplit ⟨e,a⟩ n
    change SplitAt (iter next n y) y k at d
    refine extend (d.1.trans e) ?_
    exact (show ∀ a b c : Bool, a≠b → b≠c → a=c by decide) _ _ _ d.2 a

theorem returns (k m x : Nat) : iter next (2^k*m) x % 2^k=x%2^k := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.mul_succ,add,period,ih]
#print axioms returns
end WaveReturn
