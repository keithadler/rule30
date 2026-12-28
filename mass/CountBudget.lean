import CountBasin
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint FiniteTransfer
namespace CountLift

def Arrives (k n H Z x : Nat) :=
  k≤x.log2 ∧ x.log2<k+16*(n+1) ∧ iter F (k+16*n+471-x.log2) x=Z ∧
  SurvivesTo x (k+16*n+471-x.log2+H)

def Saving (k n H : Nat) := ∀ Z m, Batch (Arrives k n H Z) m → m<n*869922706427835735

theorem count_iff : MassDiverges ↔ ∀ M, ∃ k n H, M≤k ∧ M<n ∧ Saving k n H := by
  constructor
  · intro md M
    obtain ⟨H,ok⟩ := stabilize (2^(M+16*(M+2)))
    refine ⟨M,M+1,H,by omega,by omega,?_⟩
    rintro Z m ⟨xs,_,len,a⟩
    apply Nat.lt_of_not_ge
    intro large
    obtain ⟨x,h⟩ := List.exists_mem_of_length_pos (show 0<xs.length by omega)
    obtain ⟨_,sz,_,s⟩ := a x h
    obtain ⟨T,dead⟩ := finite_seeds_terminate_iff_mass_diverges.mpr md x
    have small : x<2^(M+16*(M+2)) := Nat.lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_right (by decide) (by omega))
    apply dead
    apply ok x small _ T
    exact survivesTo_mono (by omega) s
  intro tests
  apply finite_seeds_terminate_iff_mass_diverges.mp
  intro y
  apply Classical.byContradiction
  intro bad
  have live : Immortal y := fun H => Classical.byContradiction (fun e => bad ⟨H,e⟩)
  obtain ⟨i,_,_,all⟩ := cascade live
  obtain ⟨k,n,H,late,_,test⟩ := tests i
  let a := (k-i+15)/16
  have range : k≤i+16*a ∧ i+16*a≤k+15 := by unfold a;omega
  let T := k+16*n+471
  obtain ⟨m,big,xs,nd,len,p⟩ := all a n T (by unfold T;omega)
  apply Nat.not_lt_of_ge big
  apply test (iter F (T-y.log2) y)
  refine ⟨xs,nd,len,?_⟩
  intro x hx
  obtain ⟨l,u,e,s⟩ := p x hx
  exact ⟨by omega,by omega,e,s _⟩

#print axioms count_iff
end CountLift
