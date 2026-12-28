import MarkerLift
import PairCount
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint Continuation
namespace CountLift
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- One head works for every choice of the free bits below the marker. -/
theorem lift422 {b : Nat} (tip : b∈tips) :
    ∃ h∈reps, ∀ r Z, Z >>> (r+264)=Continuation.marker b → Lift (r+4701) h 422 Z := by
  obtain ⟨a,m,head,origin⟩ := origins tip
  refine ⟨_,head,?_⟩
  intro r Z top w len
  obtain ⟨Y,u,e,p⟩ := any_word (r:=r) (heads tip).1 top (w.drop 158)
    (by rw [List.length_drop,len])
  have eq : Y >>> (r+3060)=b := by
    rw [show r+3060=r+2925+135 by omega,Nat.shiftRight_add,p,
      ← Nat.shiftRight_add]
    exact (heads tip).2.1
  have l : Lift (r+4701) (a >>> 1700) 158 Y := extendBand (by omega) a m rfl
    (by rw [show r+4701-1799+158=r+3060 by omega,eq,origin])
  obtain ⟨x,v,f,h⟩ := l (w.take 158) (by rw [List.length_take,len];omega)
  refine ⟨x,?_,?_,h⟩
  · rw [show 422=158+264 by decide,trace_add,v,f,u,List.take_append_drop]
  rw [show 422=158+264 by decide,iter_F_add,f,e]

/-- The final d ticks lead to a reset on the original orbit. A gap
may cross either join, including tick 422. -/
theorem orbit {y t r b : Nat} (nz : y≠0) (late : 24946≤t)
    (width : y.log2+t=r+4859) (top : iter F t y >>> (r+3060)=b) (tip : b∈tips) :
    ∃ h∈reps, ∀ d, d≤50 → Lift (r+4701) h (422+d) (iter F (t+264+d) y) := by
  obtain ⟨h,head,l⟩ := lift422 tip
  have m := FifthBand.ready.2 y nz t r (by omega) (by omega)
  have id := (heads tip).2.2.2.2 _ m (by rw [← Nat.shiftRight_add,top])
  refine ⟨h,head,?_⟩
  intro d hi w len
  obtain ⟨Z,tr,meet,band⟩ := MarkerLift.rewind (t:=t+264) (d:=d) (q:=r+264)
    nz (by omega) (by omega) hi (w.drop 422) (by rw [List.length_drop,len];omega)
  rw [iter_F_add,iter_F_shiftRight,id] at band
  obtain ⟨x,v,f,p⟩ := l r Z band (w.take 422) (by rw [List.length_take,len];omega)
  exact ⟨x,by rw [trace_add,v,f,tr,List.take_append_drop],by rw [iter_F_add,f,meet],p⟩

theorem progress {y : Nat} (live : Immortal y) :
    ∃ i, y.log2+24798≤i ∧ i≤y.log2+24812 ∧ i%2=y.log2%2 ∧ ∀ n,
      ∃ d Z h, 132≤d ∧ d≤140 ∧ d%2=0 ∧ h∈reps ∧ Immortal Z ∧
        Z=iter F (i+16*n+332+d-y.log2) y ∧ Lift (i+16*n) h (332+d) Z := by
  obtain ⟨s,b,lo,hi,even,tip,a⟩ := phase (nonzero live)
  let u := s+7856
  refine ⟨y.log2+u-158,by unfold u;omega,by unfold u;omega,by unfold u;omega,?_⟩
  intro n
  let t := u+16*n
  let r := y.log2+t-4859
  have time : 24946≤t ∧ t%16=s%16 ∧ t%2=0 := by unfold t u;omega
  have band := a t (by omega) time.2.1
  rw [show y.log2+t-1799=r+3060 by unfold r;omega] at band
  obtain ⟨h,head,l⟩ := orbit (nonzero live) time.1 (by unfold r;omega) band tip
  obtain ⟨j,hj,z,_⟩ := survivesTo_exists_reset_in_five_even_steps y ((t+306)/2) 1
    (by decide) (live _)
  let d := 132+2*j
  rw [show 2*((t+306)/2+j)=t+264+(42+2*j) by omega] at z
  have ok := (atReset live (t:=t+264+(42+2*j)) z).2
  refine ⟨d,_,h,by unfold d;omega,by unfold d;omega,by unfold d;omega,head,ok,?_,?_⟩
  · congr 1;unfold d t;omega
  rw [show y.log2+u-158+16*n=r+4701 by unfold r t;omega,
      show 332+d=422+(42+2*j) by unfold d;omega]
  exact l _ (by omega)
end CountLift
