import LongOrbit
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint FiniteTransfer MixedClock
namespace CountLift.Basin
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
theorem shorten54 {i h D Z r : Nat} (wide : 99≤i) (head : h∈reps)
    (all : Lift i h D Z) (small : r≤54) (le : r≤D) :
    ∃ a∈HeadBand.s100, Lift (i+r) a (D-r) Z := by
  have cert : reps.all (fun b => (List.range 55).all
    (fun k => decide (iterR k b∈HeadBand.s100)))=true := by decide +kernel
  have mem := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp cert _ head)
    r (List.mem_range.mpr (by omega)))
  refine ⟨_,mem,?_⟩
  intro w len
  obtain ⟨x,tr,m,p⟩ := all (List.replicate r false++w)
    (by rw [List.length_append,List.length_replicate,len];omega)
  have eq : D=r+(D-r) := by omega
  rw [eq,trace_add] at tr
  rw [eq,iter_F_add] at m
  exact ⟨iter F r x,List.append_inj_right tr (by rw [trace_length,List.length_replicate]),m,
    by rw [show i+r-99=i-99+r by omega,iter_F_shiftRight,p]⟩


theorem saturateAt {i b h Y : Nat} (wide : 99≤i) (lo : i≤b) (hi : b≤i+40) (head : h∈reps)
    (lift : Lift i h (b-i+464) Y) (live : SurvivesTo Y 11)
    (j : Nat) (small : j≤8) : Batch (AtReset b j Y) (quota j) := by
  induction j with
  | zero => exact ⟨[],by simp,rfl,by simp⟩
  | succ j ih =>
    obtain ⟨xs,nd,len,p⟩ := ih (by omega)
    obtain ⟨c,hb,f⟩ := shorten54 (r:=b-i+2*j) (by omega) head lift (by omega) (by omega)
    rw [show b-i+464-(b-i+2*j)=464-2*j by omega] at f
    have a : Batch (fun x => AtReset b (j+1) Y x ∧ x.log2=b+2*j)
        (tally (464-2*j)) := by
      apply collect (obs:=fun x => trace x (464-2*j)) (unique _)
      intro w m
      obtain ⟨legal,l⟩ := sound m
      obtain ⟨x,tr,e,hi⟩ := f w l
      have sz := (size_of_head (k:=i+(b-i+2*j)) (u:=x) (by omega) (by rwa [hi])).2
      refine ⟨x,⟨⟨by omega,by omega,?_,?_⟩,by omega⟩,tr⟩
      · rwa [show b+464-x.log2=464-2*j by omega]
      rw [show b+464-x.log2=464-2*j by omega]
      unfold SurvivesTo
      rw [trace_add,tr,e]
      exact (OddDescent.glue w legal _ live (by intro he; have hh := trace_length Y 11; rw [he] at hh; contradiction)).1
    obtain ⟨ys,dd,ln,q⟩ := a
    refine ⟨xs++ys,List.nodup_append.mpr ⟨nd,dd,?_⟩,by rw [List.length_append,len,ln,quota],?_⟩
    · intro x hx y hy eq
      subst y
      exact Nat.ne_of_lt (p x hx).2.1 (q x hy).2
    intro x hx
    rcases List.mem_append.mp hx with m|m
    · obtain ⟨l,u,t⟩ := p x m
      exact ⟨l,by omega,t⟩
    exact (q x m).1


def FullReset (b Y : Nat) := Batch (AtReset b 8 Y) 869922706427835735

theorem saturated {i b h Y : Nat} (wide : 99≤i) (lo : i≤b) (hi : b≤i+40)
    (head : h∈reps) (lift : Lift i h (b-i+464) Y) (live : Immortal Y) : FullReset b Y := by
  have a := saturateAt wide lo hi head lift (live _) 8 (by decide)
  rwa [quota8] at a

theorem splice {i h a d Z : Nat} (l : Lift i h (a+d) Z) (live : Immortal Z)
    {v : ResetCount.Word} (legal : Blocks v) (len : v.length=d) :
    ∃ Y, trace Y d=v ∧ iter F d Y=Z ∧ Immortal Y ∧ Lift i h a Y := by
  obtain ⟨Y,t,m,p⟩ := CountLift.split l v len
  refine ⟨Y,t,m,?_,p⟩
  intro H
  apply survivesTo_mono (show H≤d+(H+1) by omega)
  unfold SurvivesTo
  rw [trace_add,t,m]
  exact (OddDescent.glue v legal _ (live _) (by simp [trace])).1

theorem fan {y b : Nat} (live : Immortal y) (late : y.log2+28200≤b)
    (same : b%2=y.log2%2) :
    ∃ D Z, 32≤D ∧ D≤40 ∧ D%2=0 ∧ Immortal Z ∧ Z=iter F (b+464+D-y.log2) y ∧
      ∀ r, r≤16 → ∀ w∈words (D-r), ∃ Y, FullReset (b+r) Y ∧ Immortal Y ∧
        trace Y (D-r)=w ∧ iter F (D-r) Y=Z := by
  obtain ⟨i,h,d,Z,l,u,wide,head,lo,hi,e,z,eq,p⟩ := aligned live late same
  refine ⟨16+d,Z,by omega,by omega,by omega,z,?_,?_⟩
  · rwa [show b+464+(16+d)=b+480+d by omega]
  intro r small w m
  rw [show b-i+480+d=b+r-i+464+(16+d-r) by omega] at p
  obtain ⟨Y,t,f,a,q⟩ := splice p z (sound m).1 (sound m).2
  exact ⟨Y,saturated wide (by omega) (by omega) head q a,a,t,f⟩

end CountLift.Basin
