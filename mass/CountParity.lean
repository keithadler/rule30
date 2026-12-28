import CountProduct
import DenseOnly

open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint FiniteTransfer

namespace CountLift
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

/-- Drop up to fourteen initial ticks from a full reconstruction.
The dropped observations need not be legal. -/
theorem shorten {i h D Z r : Nat} (wide : 99≤i) (head : h∈reps)
    (all : Lift i h D Z) (small : r≤14) (le : r≤D) :
    ∃ a∈HeadBand.s100, Lift (i+r) a (D-r) Z := by
  have cert : reps.all (fun b => (List.range 15).all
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

theorem permanent {i h D Z : Nat} (wide : 99≤i) (head : h∈HeadBand.s100)
    (all : Lift i h D Z) (live : Immortal Z) :
    Batch (Permanent i h D Z) (tally D) := by
  apply collect (obs:=fun x => trace x D) (unique D)
  intro w mem
  obtain ⟨legal,len⟩ := sound mem
  obtain ⟨x,tr,eq,hi⟩ := all w len
  have sz := size_of_head (u:=x) wide (by rwa [hi])
  refine ⟨x,⟨sz.2,hi,eq,?_⟩,tr⟩
  intro H
  apply survivesTo_mono (show H≤D+(H+1) by omega)
  unfold SurvivesTo
  rw [trace_add,tr,eq]
  exact (OddDescent.glue w legal _ (live _) (by simp [trace])).1

theorem parity {y : Nat} (live : Immortal y) {k : Nat}
    (late : y.log2+24812≤k) (same : k%2=y.log2%2) :
    ∃ D h Z, 450≤D ∧ D≤472 ∧ D%2=0 ∧ h∈HeadBand.s100 ∧
      Z=iter F (k+D-y.log2) y ∧ Immortal Z ∧
      53932678988074398≤tally D ∧ Batch (Permanent k h D Z) (tally D) := by
  obtain ⟨i,l,h,even,all⟩ := progress live
  let n := (k-i)/16
  let r := (k-i)%16
  have align : i+16*n+r=k ∧ r≤14 ∧ r%2=0 := by unfold n r;omega
  obtain ⟨d,Z,a,lo,hi,e,mem,z,eq,p⟩ := all n
  obtain ⟨b,hb,q⟩ := shorten (by omega) mem p align.2.1 (by omega)
  rw [align.1] at q
  refine ⟨332+d-r,b,Z,by omega,by omega,by omega,hb,?_,z,
    broad (by omega) (by omega) (by omega),permanent (by omega) hb q z⟩
  rw [eq,show k+(332+d-r)-y.log2=i+16*n+332+d-y.log2 by omega]

def Eligible (k H x : Nat) := x.log2=k ∧ SurvivesTo x H ∧
  ∀ t s, t≤H → s≤H → 4≤s → k+t≤2*s → readBit x t=false → Weighted.Dense x t s

def Below (k H : Nat) := ∀ n, Batch (Eligible k H) n → n<53932678988074398

theorem parity_iff : MassDiverges ↔ ∀ p, p<2 → ∀ M,
    ∃ k H, M≤k ∧ k%2=p ∧ Below k H := by
  constructor
  · intro md p hp M
    let k := 2*M+p
    obtain ⟨H,ok⟩ := stabilize (2^(k+1))
    refine ⟨k,H,by unfold k;omega,by unfold k;omega,?_⟩
    rintro n ⟨xs,_,len,a⟩
    apply Nat.lt_of_not_ge
    intro large
    obtain ⟨x,h⟩ := List.exists_mem_of_length_pos (show 0<xs.length by omega)
    obtain ⟨sz,s,_⟩ := a x h
    obtain ⟨T,dead⟩ := finite_seeds_terminate_iff_mass_diverges.mpr md x
    exact dead (ok x (by rw [← sz];exact Nat.lt_log2_self) s T)
  intro tests
  apply finite_seeds_terminate_iff_mass_diverges.mp
  intro y
  apply Classical.byContradiction
  intro bad
  have live : Immortal y := fun H => Classical.byContradiction (fun e => bad ⟨H,e⟩)
  obtain ⟨k,H,l,same,test⟩ := tests (y.log2%2) (by omega) (y.log2+24812)
  obtain ⟨D,_,_,_,_,_,_,_,_,big,xs,nd,len,all⟩ := parity live l same
  apply Nat.not_lt_of_ge big
  apply test
  refine ⟨xs,nd,len,?_⟩
  intro x hx
  obtain ⟨sz,_,_,alive⟩ := all x hx
  exact ⟨sz,alive H,fun t s _ _ base size z =>
    Weighted.necessary (nonzero alive) z base (by omega) (alive _)⟩
#print axioms parity
#print axioms parity_iff
end CountLift
