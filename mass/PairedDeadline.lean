import PairedSuffix
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier Repeat84 Endpoint SecondTen
namespace Paired
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 4096

def count (m : Nat) := 2^104*(m+1)
def offset (m : Nat) := 84*count m
def copies (m : Nat) := count m-30
def cut (a : Bool) (m : Nat) := boundary a (copies m)
theorem enough (m : Nat) : 30≤count m ∧ m≤offset m ∧ offset m%16=0 := by
  unfold offset count
  simp only [show (2:Nat)^104=20282409603651670423947251286016 by decide]
  omega

theorem cut_eq (a : Bool) (m : Nat) : cut a m=offset m+(504-ticks a) := by
  have h := enough m
  unfold cut boundary stem copies offset
  have := bounds a
  omega

theorem shrink (a : Bool) (m x : Nat) {H : Nat} (lo : 84≤H) (hi : H≤188) :
    SurvivesTo (family a (copies m) x) (offset m+(ticks a+H)) ↔ SurvivesTo (small a x) H := by
  have size : copies m+31=count m+1 := by unfold copies;have := enough m;omega
  rw [show offset m+(ticks a+H)=ticks a+(84*count m+H) by unfold offset;omega,
    start_ok _ _ _ _ (by omega),size]
  have st := WaveReturn.strip (count m) (rim a x) (H-84)
  rw [Nat.add_sub_of_le lo] at st
  rw [st]
  have h := congrArg (List.take H) (WaveReturn.tail_trace 104 m.succ (rim a x))
  rw [trace_take _ _ _ (by omega),trace_take _ _ _ (by omega),WaveReturn.evolve] at h
  unfold SurvivesTo
  rw [show trace (rep wave 1 (iter next (count m) (rim a x))) H=trace (small a x) H from h]

theorem deadline {a : Bool} {m q y : Nat} (lo : offset m+340≤q) (hi : q≤offset m+355)
    (tip : y >>> q ∈ deepTips) (tr : trace y (ticks a)=pairWord a)
    (post : follow a y (cut a m)) : ¬SurvivesTo y (offset m+364) := by
  intro ok
  let x := y >>> cut a m
  have h : 176≤ticks a ∧ ticks a≤182 := by cases a <;> decide
  have size := cut_eq a m
  have t : x >>> (q-cut a m)∈deepTips := by
    unfold x
    rwa [← Nat.shiftRight_add,Nat.add_sub_of_le (by omega : cut a m≤q)]
  have d : Dead a (q-cut a m) := by
    cases a
    · change cut false m=offset m+328 at size
      exact deadfalse _ (by omega) (by omega)
    · change cut true m=offset m+322 at size
      exact deadtrue _ (by omega) (by omega)
  apply d x t
  unfold finalH
  apply (shrink a m x (by omega) (by omega)).mp
  have id : y=family a (copies m) x := identify tr post
  rw [← id,show ticks a+(364-ticks a)=364 by omega]
  exact ok
#print axioms deadline
end Paired
