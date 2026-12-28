import EndpointBand
import EndpointPhase
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount
namespace Endpoint
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

/-- Preserve 1800 cells at a prescribed intermediate time. -/
theorem rewind {y t d q : Nat} (nz : y≠0) (late : 17092+158≤t+d)
    (width : q+1799=y.log2+t) (hi : d≤158)
    (w : Word) (len : w.length=d) :
    ∃ Y, trace Y d=w ∧ iter F d Y=iter F (t+d) y ∧
      Y >>> q=iter F t y >>> q := by
  let m := 158-d
  let a := t-m
  let r := y.log2+a-3799
  have pos : 17092≤a ∧ a+m=t ∧ m+d=158 := by unfold a m; omega
  have mem := EndpointBand.ready.2 y nz a r pos.1 (by unfold r; omega)
  obtain ⟨p,_,law⟩ := List.any_eq_true.mp (List.all_eq_true.mp EndpointBand.routes _ mem)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at law
  obtain ⟨x,tr,eq,ag⟩ := History.rewind p _ _ _ law.2 (List.replicate m false++w)
    (by rw [List.length_append,List.length_replicate,len,law.1];omega)
  rw [List.length_append,List.length_replicate,len,trace_add] at tr
  rw [List.length_append,List.length_replicate,len,← iter_F_add,
    show a+(m+d)=t+d by omega,iter_F_add] at eq
  have high : x >>> (r+2000)=iter F a y >>> (r+2000) := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight]
    exact ag _ (by omega)
  refine ⟨iter F m x,List.append_inj_right tr (by rw [trace_length,List.length_replicate]),eq,?_⟩
  rw [show q=r+2000+m by unfold r; omega,← pos.2.1,iter_F_add,iter_F_shiftRight,
      iter_F_shiftRight,high]

def Middle (q b d Z : Nat) := ∀ w : Word, w.length=d →
    ∃ Y, trace Y d=w ∧ iter F d Y=Z ∧ Y >>> q=b

def Fork (q b H : Nat) := ∃ d Z, 150≤d ∧ d≤158 ∧ d%2=0 ∧
    SurvivesTo Z H ∧ Middle q b d Z

theorem force {y t q b H : Nat} (nz : y≠0) (late : 17100≤t) (even : t%2=0)
    (width : q+1799=y.log2+t) (band : iter F t y >>> q=b)
    (time : 11≤H) (ok : SurvivesTo y (t+158+H)) : Fork q b H := by
  obtain ⟨j,hj,_,surv,_⟩ := survivesTo_exists_reset_in_five_even_steps y ((t+150)/2) H
    (by omega) (survivesTo_mono (by omega) ok)
  let d := 150+2*j
  rw [show 2*((t+150)/2+j)=t+d by unfold d; omega] at surv
  refine ⟨d,_,by unfold d;omega,by unfold d;omega,by unfold d;omega,surv,?_⟩
  intro w len
  rw [← band]
  exact rewind nz (by unfold d;omega) width (by unfold d;omega) w len

theorem nested {q b H : Nat} (wide : 158≤q) (tip : b∈tips) (time : 11≤H)
    (f : Fork q b H) :
    ∃ d Z n, 150≤d ∧ d≤158 ∧ d%2=0 ∧ 154603≤n ∧
      Batch (fun Y => Y >>> q=b ∧ iter F d Y=Z ∧ SurvivesTo Y (d+H) ∧
        ∃ h∈Frame80.reps, Full (q+1641) h 158 Y (d+H)) n := by
  obtain ⟨d,Z,lo,hi,e,s,m⟩ := f
  refine ⟨d,Z,_,lo,hi,e,(minimum lo hi e).1,?_⟩
  apply collect (obs:=fun Y => trace Y d) (unique d)
  intro w mem
  obtain ⟨hw,l⟩ := sound mem
  obtain ⟨Y,tr,meet,band⟩ := m w l
  have ok : SurvivesTo Y (d+H) := by
    unfold SurvivesTo
    rw [trace_add,tr,meet]
    exact (OddDescent.glue w hw _ s (by intro a; have := trace_length Z H; rw [a,List.length_nil] at this;omega)).1
  obtain ⟨h,head,a⟩ := lift wide tip band
  exact ⟨Y,⟨band,meet,ok,h,head,full (by omega) head a (by omega) ok⟩,tr⟩
#print axioms force
#print axioms nested
end Endpoint
