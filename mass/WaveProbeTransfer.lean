import WaveTransfer
import PairCut
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Endpoint Repeat84
namespace WaveReturn
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem evolve (n x : Nat) : iter F (84*n) (rep wave (n+1) x) =
    rep wave 1 (iter next n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [show 84*(n+1)=84+84*n by omega,iter_F_add,step,ih]
    rw [show iter next (n+1) x=iter next n (next x) by
      rw [Nat.add_comm,add]; rfl]

theorem tail_trace (k m x : Nat) :
    trace (iter F (84*(2^k*m)) (rep wave (2^k*m+1) x)) (84+k) =
    trace (rep wave 1 x) (84+k) := by
  rw [evolve]
  exact (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mpr
    (rep_congr wave _ _ 1 k (returns k m x))

def shift (m : Nat) := 84*(2^125*m)

theorem mixed_probe {q y m : Nat} (lo : shift m+159≤q) (hi : q≤shift m+198)
    (tip : y >>> q∈deepTips)
    (pre : ∀ t, t<shift m+84 → readBit y t=clock t)
    (switches : trace (iter F (shift m) y) 158=probe) :
    ¬SurvivesTo y (shift m+209) := by
  have eq : shift m+84=84*(2^125*m+1) := by unfold shift;omega
  rw [eq] at pre
  obtain ⟨x,id⟩ : ∃ x, y=rep wave (2^125*m+1) x := ⟨_,identify (by omega) pre⟩
  rw [id] at tip switches ⊢
  have top := high (2^125*m+1) x (q-(shift m+84))
  rw [← eq,Nat.add_sub_of_le (by omega : shift m+84≤q)] at top
  rw [top] at tip
  have past : trace (rep wave 1 x) 158=probe := by
    have a := congrArg (List.take 158) (tail_trace 125 m x)
    rw [trace_take _ _ _ (by decide),trace_take _ _ _ (by decide)] at a
    exact a.symm.trans switches
  intro ok
  apply probe_dead (n:=84*1+(q-(shift m+84))) (by omega) (by omega) (by rw [high];exact tip) past
  exact (transfer m x 125).mp ok
#print axioms mixed_probe

theorem sharp_mixed (m : Nat) : ∃ y, y >>> (shift m+198)∈deepTips ∧
    (∀ t, t<shift m+84 → readBit y t=clock t) ∧
    trace (iter F (shift m) y) 158=probe ∧
    SurvivesTo y (shift m+208) ∧ ¬SurvivesTo y (shift m+209) := by
  obtain ⟨z,b,tr,ok,_⟩ := sharp_probe
  have pref : trace z 84=trace wave 84 := by
    rw [← trace_take z 84 158 (by decide),tr]
    decide +kernel
  let x := z >>> 84
  have e : z=rep wave 1 x := by
    have low := (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mp pref
    rw [Nat.mod_eq_of_lt (by decide : wave<2^84)] at low
    exact (Repeat84.split z 84).trans (by rw [low];rfl)
  let y := rep wave (2^125*m+1) x
  have top : y >>> (shift m+198)∈deepTips := by
    rw [e,show 198=84*1+114 by decide,high] at b
    unfold y
    rw [show shift m+198=84*(2^125*m+1)+114 by unfold shift;omega,high]
    exact b
  have run : ∀ t, t<shift m+84 → readBit y t=clock t := by
    rw [show shift m+84=84*(2^125*m+1) by unfold shift;omega]
    exact wave_read _ _
  have t : trace (iter F (shift m) y) 158=probe := by
    have h := congrArg (List.take 158) (tail_trace 125 m x)
    rw [trace_take _ _ _ (by decide),trace_take _ _ _ (by decide),← e,tr] at h
    exact h
  refine ⟨y,top,run,t,?_,mixed_probe (m:=m) (by omega) (by omega) top run t⟩
  rw [e] at ok
  unfold y shift
  rw [show 2^125*m=2^124*(2*m) by rw [← Nat.mul_assoc]]
  exact (transfer (2*m) x 124).mpr ok
#print axioms sharp_mixed
end WaveReturn
