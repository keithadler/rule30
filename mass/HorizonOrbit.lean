import CountBudget
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint Continuation
namespace CountLift
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem finite_progress {y L : Nat} (nz : y≠0) (live : SurvivesTo y L) :
    ∃ i, y.log2+24798≤i ∧ i≤y.log2+24812 ∧ i%2=y.log2%2 ∧ ∀ n, i+16*n+473≤L+y.log2 →
      ∃ d Z h, 132≤d ∧ d≤140 ∧ d%2=0 ∧ h∈reps ∧ SurvivesTo Z (L+y.log2-(i+16*n+332+d)) ∧
        Z=iter F (i+16*n+332+d-y.log2) y ∧ Lift (i+16*n) h (332+d) Z := by
  obtain ⟨s,b,lo,hi,even,tip,a⟩ := phase nz
  let u := s+7856
  refine ⟨y.log2+u-158,by unfold u;omega,by unfold u;omega,by unfold u;omega,?_⟩
  intro n late
  let t := u+16*n
  let r := y.log2+t-4859
  have time : 24946≤t ∧ t%16=s%16 ∧ t%2=0 := by unfold t u;omega
  have band := a t (by omega) time.2.1
  rw [show y.log2+t-1799=r+3060 by unfold r;omega] at band
  obtain ⟨h,head,l⟩ := orbit nz time.1 (by unfold r;omega) band tip
  obtain ⟨j,hj,z,_⟩ := survivesTo_exists_reset_in_five_even_steps y ((t+306)/2) 1
    (by decide) (survivesTo_mono (by unfold t;omega) live)
  let d := 132+2*j
  rw [show 2*((t+306)/2+j)=t+264+(42+2*j) by omega] at z
  let v := t+264+(42+2*j)
  have shift := survivesTo_shift_at_even_zero y (v/2) (L-v)
    (survivesTo_mono (by unfold v;omega) live)
  rw [show 2*(v/2)=v by unfold v;omega] at shift
  have ok := (shift z).1
  rw [show L-v=L+y.log2-(y.log2+u-158+16*n+332+d) by unfold v t d;omega] at ok
  refine ⟨d,_,h,by unfold d;omega,by unfold d;omega,by unfold d;omega,head,ok,?_,?_⟩
  · congr 1;unfold v d t;omega
  rw [show y.log2+u-158+16*n=r+4701 by unfold r t;omega,
      show 332+d=422+(42+2*j) by unfold d;omega]
  exact l _ (by omega)
end CountLift
