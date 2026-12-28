import FiniteBasin
import FiniteGaps
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint FiniteTransfer
namespace CountLift
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

theorem cutoff {k n H y : Nat} (test : Saving k n H) (nz : y≠0)
    (small : y.log2+24812≤k) :
    ¬SurvivesTo y (k+16*n+471-y.log2+max H 1) := by
  intro live
  obtain ⟨i,_,hi,all⟩ := Finite.chain nz live
  let a := (k-i+15)/16
  have range : k≤i+16*a ∧ i+16*a≤k+15 := by unfold a;omega
  let T := k+16*n+471
  obtain ⟨m,big,xs,nd,len,p⟩ := all a n T (by unfold T;omega) (by unfold T;omega)
  apply Nat.not_lt_of_ge big
  apply test (iter F (T-y.log2) y)
  refine ⟨xs,nd,len,?_⟩
  intro x hx
  obtain ⟨l,u,e,s⟩ := p x hx
  exact ⟨by omega,by omega,e,survivesTo_mono (by omega) s⟩

theorem free_seed (e : Nat) : ∃ y : Nat, y≠0 ∧ y.log2=e ∧ SurvivesTo y e := by
  obtain ⟨x,s,_⟩ := AbstractGaps.finite e
  have le : e≤(AbstractGaps.history 0 e ++ [false]).length := by
    have := (AbstractGaps.legal 0 e).2
    rw [List.length_append];omega
  have h := survivesTo_mono le s
  let b := x%2^e
  have small : b<2^e := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have nz : b+2^e≠0 := by omega
  refine ⟨_,nz,(Nat.log2_eq_iff nz).mpr ⟨by omega,(add_two_pow_mod_and_bits small).1⟩,?_⟩
  have eq : trace (b+2^e) e=trace x e := by
    apply (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mpr
    simp [b]
  unfold SurvivesTo
  rw [eq]
  exact h

theorem saving_floor {k n H : Nat} (test : Saving k n H) :
    k<50095+16*n+max H 1 := by
  apply Nat.lt_of_not_ge
  intro big
  obtain ⟨y,nz,size,s⟩ := free_seed (k-24812)
  exact cutoff test nz (by omega) (survivesTo_mono (by omega) s)
end CountLift
