import SavingFloor
import BasinCut
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint FiniteTransfer
namespace CountLift
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

/-- After discarding the last r+1 blocks, half the original budget suffices. -/
def Half (k n H r : Nat) : Prop :=
  ∀ Z a, Batch (Early k n H Z r) a → 2*a≤n*869922706427835735

theorem half_saving {k n H r : Nat} (time : 20≤H) (long : 12*5^r≤n)
    (h : Half k n H r) : Saving k n H := by
  apply saving_of_early (r:=r) time
  intro Z a rows
  have := h Z a rows
  have c := trailing_cap r
  omega

theorem early_iff : MassDiverges ↔ ∀ M, ∃ k n H r, M≤k ∧ M<n ∧ M≤r ∧
    20≤H ∧ 12*5^r≤n ∧ Half k n H r := by
  constructor
  · intro md M
    let n := M+1+12*5^M
    obtain ⟨H,ok⟩ := stabilize (2^(M+16*(n+1)))
    refine ⟨M,n,H+20,M,by omega,by unfold n;omega,by omega,by omega,by unfold n;omega,?_⟩
    rintro Z a ⟨xs,_,len,p⟩
    by_cases hz : a=0
    · omega
    obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (show 0<xs.length by omega)
    obtain ⟨_,sz,_,s⟩ := (p x hx).1
    have small : x<2^(M+16*(n+1)) := Nat.lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨T,dead⟩ := finite_seeds_terminate_iff_mass_diverges.mpr md x
    exact absurd (ok x small (survivesTo_mono (by omega) s) T) dead
  intro tests
  apply count_iff.mpr
  intro M
  obtain ⟨k,n,H,r,a,b,_,time,long,h⟩ := tests M
  exact ⟨k,n,H,a,b,half_saving time long h⟩

#print axioms variable_cap
#print axioms root_size
#print axioms recent
#print axioms trailing_cap
#print axioms strict_tail
#print axioms residual
#print axioms Finite.chain
#print axioms cutoff
#print axioms saving_floor
#print axioms half_saving
#print axioms early_iff
end CountLift
