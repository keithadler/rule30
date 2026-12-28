import SixMerge
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint WaveReturn Repeat84
namespace SixMerge
set_option maxRecDepth 60000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 4096

theorem run_length : (sixes 489).length=2934 := by decide +kernel

theorem plant {q b : Nat} (wide : 3142≤q) (tip : b∈tips)
    (v : Word) (room : 3142+v.length≤q) :
    ∃ U, Six q b U ∧ trace U (2934+v.length)=sixes 489++v := by
  obtain ⟨_,_,head,e⟩ := JointThird.source tip
  let h := word false 0 ++ sixes 489
  have len : h.length=3142 := by unfold h;rw [List.length_append,(legal false 0).2,run_length]
  let t := h++v
  have build (c : Nat) (hc : c ∈ deepTips) (eq : c >>> 135=b) :
      ∃ U, Six q b U ∧ trace U (2934+v.length)=sixes 489++v := by
    let y := join q (seedOfTrace t%2^q) c
    have top : y >>> q=c := Repeat84.drop _ _ _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))
    have lock : Locked (q+135) b y := by
      constructor
      · rw [Nat.shiftRight_add,top,eq]
      rw [Nat.add_sub_cancel,top]; exact hc
    have tr : trace y t.length=t := by
      apply Eq.trans _ (seedOfTrace_spec t).2
      apply (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mpr
      have dvd := Nat.pow_dvd_pow 2 (show t.length≤q by unfold t;rw [List.length_append,len];omega)
      unfold y
      rw [← Nat.mod_mod_of_dvd _ dvd,crop,Nat.mod_mod,Nat.mod_mod_of_dvd _ dvd]
    have pref : trace y 3142=h := by
      have g := congrArg (List.take 3142) tr
      rw [trace_take _ _ _ (by unfold t;rw [List.length_append,len];omega)] at g
      unfold t at g
      rw [List.take_append,len,Nat.sub_self,List.take_zero,List.append_nil,
        List.take_of_length_le (by omega : h.length≤3142)] at g
      exact g
    have low := (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection 3142 y (row false 0) []).1.mp
      (pref.trans fixed.symm)
    rw [Nat.mod_eq_of_lt (check false 0).1] at low
    refine ⟨_,splice wide lock low,?_⟩
    rw [show t.length=208+(2934+v.length) by unfold t;rw [List.length_append,len];omega,trace_add] at tr
    unfold t h at tr
    rw [List.append_assoc] at tr
    exact List.append_inj_right tr (by rw [trace_length,(legal false 0).2])
  exact build _ head e

theorem floor {q b H : Nat} (wide : 3142≤q) (tip : b∈tips)
    (miss : ∀ U, SurvivesTo U H → ¬Six q b U) : q-208<H := by
  apply Nat.lt_of_not_ge
  intro le
  let n := q-3142
  obtain ⟨w,hw,len,_⟩ := fill_even (n:=2*(n+11)) (by omega) (by omega)
  let t := w++[false]
  have s : SurvivesTo (seedOfTrace t) t.length := by
    unfold SurvivesTo
    rw [(seedOfTrace_spec t).2]
    exact (OddDescent.glue _ hw [false] (by decide) (by decide)).1
  let v := trace (seedOfTrace t) n
  have l : v.length=n := trace_length _ _
  obtain ⟨U,six,tr⟩ := plant wide tip v (by unfold n at *;omega)
  apply miss U _ six
  apply survivesTo_mono (show H≤2934+v.length by unfold n at *;omega)
  unfold SurvivesTo
  rw [tr]
  by_cases empty : v=[]
  · rw [empty,List.append_nil]
    decide +kernel
  have ok : accept v=true := survivesTo_mono (by unfold t;rw [List.length_append];omega) s
  exact (OddDescent.glue _ (blocks 489) _ ok empty).1
#print axioms plant
#print axioms floor
end SixMerge
