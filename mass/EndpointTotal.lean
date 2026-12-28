import EndpointLift
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80
namespace Endpoint
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem combine {q b d Z : Nat} (wide : 158≤q) (tip : b∈tips)
    (mid : Middle q b d Z) : ∃ h∈reps, Lift (q+1641) h (158+d) Z := by
  obtain ⟨a,mem,head,eq⟩ := origins tip
  refine ⟨_,head,?_⟩
  intro w len
  obtain ⟨Y,tr,m,e⟩ := mid (w.drop 158) (by rw [List.length_drop,len];omega)
  have l : Lift (q+1641) (a >>> 1700) 158 Y := extendBand (by omega) a mem rfl
    (by rwa [show q+1641-1799+158=q by omega,eq])
  obtain ⟨x,tx,ex,hx⟩ := l (w.take 158) (by rw [List.length_take,len];omega)
  exact ⟨x,by rw [trace_add,tx,ex,tr,List.take_append_drop],by rw [iter_F_add,ex,m],hx⟩

def Permanent (i h D Z x : Nat) := x.log2=i ∧ x >>> (i-99)=h ∧
    iter F D x=Z ∧ Immortal x

theorem all_live {i h D Z : Nat} (wide : 99≤i) (head : h∈reps)
    (lift : Lift i h D Z) (live : Immortal Z) : Batch (Permanent i h D Z) (tally D) := by
  apply collect (obs:=fun x => trace x D) (unique D)
  intro w mem
  obtain ⟨hw,l⟩ := sound mem
  obtain ⟨x,⟨k,a,m,_⟩,tr⟩ := realized wide head lift (by decide : 1≤1) (live 1) w hw l
  refine ⟨x,⟨k,a,m,?_⟩,tr⟩
  intro H
  apply survivesTo_mono (show H≤D+(H+1) by omega)
  unfold SurvivesTo
  rw [trace_add,tr,m]
  exact (OddDescent.glue w hw _ (live _) (by simp [trace])).1

theorem maximal {i h D Z n : Nat} (batch : Batch (Permanent i h D Z) n)
    (live : Immortal Z) : n≤tally D :=
  cap batch (fun _ a => ⟨a.2.2.2 _,a.2.2.1⟩) (startZero (by decide : 0<1) (live 1))

/-- One immortal seed would fill every legal history at each of a whole
arithmetic progression of widths, all merging into one later orbit row. -/
theorem abundance {y : Nat} (live : Immortal y) :
    ∃ i, y.log2+16942≤i ∧ i≤y.log2+16956 ∧ ∀ n,
      ∃ D Z h, 308≤D ∧ D≤316 ∧ h∈reps ∧ Immortal Z ∧
        Z=iter F (i+16*n+D-y.log2) y ∧ 185431544730≤tally D ∧
        Batch (Permanent (i+16*n) h D Z) (tally D) := by
  obtain ⟨s,b,lo,hi,even,tip,a⟩ := phase (nonzero live)
  let i := y.log2+s-158
  refine ⟨i,by unfold i;omega,by unfold i;omega,?_⟩
  intro n
  let t := s+16*n
  let q := y.log2+t-1799
  have late : 17100≤t ∧ t%2=0 := by unfold t;omega
  obtain ⟨j,hj,z,_⟩ := survivesTo_exists_reset_in_five_even_steps y ((t+150)/2) 1 (by decide) (live _)
  let d := 150+2*j
  have range : 150≤d ∧ d≤158 ∧ d%2=0 := by unfold d;omega
  rw [show 2*((t+150)/2+j)=t+d by unfold d;omega] at z
  have ok : Immortal (iter F (t+d) y) := (atReset live (t:=t+d) z).2
  have mid : Middle q b d (iter F (t+d) y) := by
    intro w len
    rw [← a t (by unfold t;omega) (by unfold t;omega)]
    exact rewind (nonzero live) (by omega) (by unfold q;omega) (by omega) w len
  obtain ⟨h,head,full⟩ := combine (by unfold q;omega) tip mid
  refine ⟨158+d,_,h,by omega,by omega,head,ok,?_,(total range.1 range.2.1 range.2.2).1,?_⟩
  · rw [show i+16*n+(158+d)-y.log2=t+d by unfold i t;omega]
  rw [show i+16*n=q+1641 by unfold i q t;omega]
  exact all_live (by omega) head full ok
#print axioms abundance
#print axioms maximal
end Endpoint
