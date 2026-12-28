import EdgeStart
import HeaderBarrier
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier Repeat84 WaveReturn
namespace CountLift.Header.Edge

theorem witness (m : Nat) :
    ∃ X q, m≤q ∧ 84≤q ∧ X >>> q∈MarkerBand.band ∧
    (∀ i, i<q → readBit X i=clock i) ∧ SurvivesTo X (q+19) := by
  let a := 2^95-12+2^95*m
  let X := rep wave (a+1) baseRow
  let q := 84*(a+1)+76
  have big : m≤q ∧ 84≤q := by
    unfold q a
    simp only [show (2:Nat)^95=39614081257132168796771975168 by decide]
    omega
  refine ⟨X,q,big.1,big.2,?_,?_,?_⟩
  · unfold X q
    rw [high]
    have h : baseRow >>> 76=mark := by
      unfold baseRow cap
      decide
    rw [h]
    decide +kernel
  · have eq : X%2^q=rep wave (a+2) 0%2^q := by
      have aux (n : Nat) : rep wave (n+1) 0=rep wave n (rep wave 1 0) := by
        induction n with
        | zero => rfl
        | succ n ih => rw [rep,ih];rfl
      rw [aux (a+1)]
      apply rep_congr
      rw [show baseRow%2^76=wave%2^76 by
        unfold baseRow cap;rw [crop,Nat.mod_mod]]
      decide
    have tr := (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection q X _ []).1.mpr eq
    intro i h
    have e := congrArg (fun w : List Bool => w[i]?) tr
    simp only [List.getElem?_eq_getElem (by rw [trace_length];omega : i<(trace X q).length),
      List.getElem?_eq_getElem (by rw [trace_length];omega : i<(trace (rep wave (a+2) 0) q).length),
      trace_getElem _ _ _ h,Option.some.injEq] at e
    exact e.trans (wave_read (a+1) 0 i (by unfold q at h;omega))
  · unfold X q
    rw [show 84*(a+1)+76+19=84*a+(84+95) by omega,strip]
    have h : iter next a baseRow%2^95=result%2^95 := by
      unfold a
      rw [WaveReturn.add,returns,residue]
    rw [← survivesTo_mod_pow2,rep_congr wave _ _ 1 95 h,survivesTo_mod_pow2]
    exact last
#print axioms witness
end CountLift.Header.Edge
