import WaveCases
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Endpoint Repeat84
namespace WaveReturn
set_option maxHeartbeats 3000000

theorem exact_form {m r y b : Nat} (hi : r<84)
    (head : y >>> (84*(m+1)+r)=b)
    (same : ∀ i, i<84*(m+1)+r → readBit y i=clock i) :
    y=rep wave (m+1) (cap r b) := by
  have e : y%2^(84*(m+1)+r) = rep wave (m+2) 0%2^(84*(m+1)+r) := by
    apply (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mp
    apply List.ext_getElem
    · simp [trace_length]
    intro i h _
    rw [trace_length] at h
    rw [trace_getElem _ _ _ h,trace_getElem _ _ _ h]
    exact (same i h).trans (wave_read (m+1) _ i (by omega)).symm
  have low : rep wave (m+2) 0%2^(84*(m+1)+r)=
      rep wave (m+1) (cap r b)%2^(84*(m+1)+r) := by
    have aux (a : Nat) : rep wave (a+1) 0=rep wave a (rep wave 1 0) := by
      induction a with
      | zero => rfl
      | succ a ih => rw [rep,ih];rfl
    rw [aux (m+1)]
    apply rep_congr
    rw [cap,crop,Nat.mod_mod,rep,rep,join,Nat.mul_zero,Nat.add_zero]
  have top : rep wave (m+1) (cap r b) >>> (84*(m+1)+r)=b := by
    rw [high,cap,drop _ _ _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))]
  exact (Repeat84.split y (84*(m+1)+r)).trans (by
    rw [e,low,head.trans top.symm]; exact (Repeat84.split _ _).symm)

theorem deadline {y q : Nat} (lo : 84≤q) (band : y >>> q ∈ tips)
    (same : ∀ i, i<q → readBit y i=clock i) : ¬SurvivesTo y (q+20) := by
  let m := q/84-1
  let r := q%84
  have hi : r<84 := by unfold r;omega
  have eq : q=84*(m+1)+r := by unfold m r;omega
  have a := exact_form (m:=m) hi (b:=y >>> q) (y:=y) (by rw [← eq]) (by rw [← eq];exact same)
  intro ok
  apply covered hi band m
  rwa [← a,← eq]
#print axioms deadline
end WaveReturn
