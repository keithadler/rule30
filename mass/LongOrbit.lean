import LongBand
import SharpReset
import LateWindow
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80
open Endpoint WaveReturn
open FiniteTransfer
namespace LongLift
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 8192
theorem rewind {y t d q : Nat} (nz : y≠0) (late : 28000+96≤t+d)
    (width : q+4859=y.log2+t) (hi : d≤96)
    (w : Word) (len : w.length=d) :
    ∃ Y, trace Y d=w ∧ iter F d Y=iter F (t+d) y ∧
      Y >>> q=iter F t y >>> q := by
  let m := 96-d
  let a := t-m
  let r := y.log2+a-5999
  have pos : 28000≤a ∧ a+m=t ∧ m+d=96 := by unfold a m; omega
  have mem := LongBand.ready.2 y nz a r pos.1 (by unfold r; omega)
  obtain ⟨p,_,law⟩ := List.any_eq_true.mp (List.all_eq_true.mp LongBand.routes _ mem)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at law
  obtain ⟨x,tr,eq,ag⟩ := History.rewind p _ _ _ law.2 (List.replicate m false++w)
    (by rw [List.length_append,List.length_replicate,len,law.1];omega)
  rw [List.length_append,List.length_replicate,len,trace_add] at tr
  rw [List.length_append,List.length_replicate,len,← iter_F_add,
    show a+(m+d)=t+d by omega,iter_F_add] at eq
  have high : x >>> (r+1140)=iter F a y >>> (r+1140) := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight]
    exact ag _ (by omega)
  refine ⟨iter F m x,List.append_inj_right tr (by rw [trace_length,List.length_replicate]),eq,?_⟩
  rw [show q=r+1140+m by unfold r; omega,← pos.2.1,iter_F_add,iter_F_shiftRight,
      iter_F_shiftRight,high]

end LongLift
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint Continuation
namespace CountLift
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem longOrbit {y t r b : Nat} (nz : y≠0) (late : 28100≤t)
    (width : y.log2+t=r+4859) (top : iter F t y >>> (r+3060)=b) (tip : b∈tips) :
    ∃ h∈reps, ∀ d, d≤96 → Lift (r+4701) h (422+d) (iter F (t+264+d) y) := by
  obtain ⟨h,head,l⟩ := lift422 tip
  have m := FifthBand.ready.2 y nz t r (by omega) (by omega)
  have id := (heads tip).2.2.2.2 _ m (by rw [← Nat.shiftRight_add,top])
  refine ⟨h,head,?_⟩
  intro d hi w len
  obtain ⟨Z,tr,meet,band⟩ := LongLift.rewind (t:=t+264) (d:=d) (q:=r+264)
    nz (by omega) (by omega) hi (w.drop 422) (by rw [List.length_drop,len];omega)
  rw [iter_F_add,iter_F_shiftRight,id] at band
  obtain ⟨x,v,f,p⟩ := l r Z band (w.take 422) (by rw [List.length_take,len];omega)
  exact ⟨x,by rw [trace_add,v,f,tr,List.take_append_drop],by rw [iter_F_add,f,meet],p⟩

end CountLift
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint FiniteTransfer MixedClock
namespace CountLift.Basin
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem aligned {y b : Nat} (live : Immortal y) (late : y.log2+28200≤b)
    (same : b%2=y.log2%2) :
    ∃ i h d Z, i≤b ∧ b≤i+14 ∧ 99≤i ∧ h∈reps ∧ 16≤d ∧ d≤24 ∧ d%2=0 ∧
      Immortal Z ∧ Z=iter F (b+480+d-y.log2) y ∧ Lift i h (b-i+480+d) Z := by
  obtain ⟨s,tip,lo,hi,even,mem,a⟩ := phase (nonzero live)
  let t := s+16*((b+158-y.log2-s)/16)
  let r := y.log2+t-4859
  let i := r+4701
  have ht : 28100≤t ∧ t%16=s%16 ∧ t%2=0 ∧ i≤b ∧ b≤i+14 ∧ 99≤i := by
    unfold i r t;omega
  have band := a t (by omega) ht.2.1
  rw [show y.log2+t-1799=r+3060 by unfold r;omega] at band
  obtain ⟨h,head,l⟩ := longOrbit (nonzero live) ht.1 (by unfold r;omega) band mem
  obtain ⟨j,hj,z,_⟩ := survivesTo_exists_reset_in_five_even_steps y ((b+496-y.log2)/2) 1
    (by decide) (live _)
  let d := 16+2*j
  let u := b-i+480+d-422
  have eq : 2*((b+496-y.log2)/2+j)=t+264+u := by unfold u d i r;omega
  rw [eq] at z
  refine ⟨i,h,d,_,by omega,by omega,by omega,head,by unfold d;omega,
    by unfold d;omega,by unfold d;omega,(atReset live z).2,?_,?_⟩
  · rw [← eq,show 2*((b+496-y.log2)/2+j)=b+480+d-y.log2 by unfold d;omega]
  rw [show b-i+480+d=422+u by unfold u;omega]
  exact l _ (by unfold u d;omega)
end CountLift.Basin
