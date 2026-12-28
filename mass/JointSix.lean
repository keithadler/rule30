import JointThird
import PairedFull
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint
namespace JointThird

private theorem prepend {x z d : Nat} {w : Word} (h : Blocks w)
    (tr : trace x d=w) (e : iter F d x=z) (live : Immortal z) : Immortal x := by
  intro H
  apply survivesTo_mono (show H≤d+(H+1) by omega)
  unfold SurvivesTo
  rw [trace_add,tr,e]
  exact (OddDescent.glue _ h _ (live _) (by simp [trace])).1

/-- Two synchronized prefixes for each continuation, all meeting one permanent U. -/
theorem six {q b U : Nat} (h : Joint q b U) (live : Immortal U) :
    ∀ i : Fin 3, ∃ z x y, Paired.Full q b z ∧ Immortal z ∧
      trace z 26=tail26 i ∧ iter F 26 z=U ∧
      Locked (q+135) b x ∧ Locked (q+135) b y ∧ Immortal x ∧ Immortal y ∧
      trace x 182=Paired.prefix182 false ∧ trace y 182=Paired.prefix182 true ∧
      iter F 182 x=z ∧ iter F 182 y=z ∧ x≠y ∧
      iter F 176 x≠iter F 176 y ∧ iter F 177 x=iter F 177 y := by
  intro i
  obtain ⟨z,f,t,m⟩ := h i
  obtain ⟨x,l,a,e⟩ := f _ (Paired.valid false).1 (Paired.valid false).2
  obtain ⟨y,r,c,g⟩ := f _ (Paired.valid true).1 (Paired.valid true).2
  have iz := prepend (legal i).1 t m live
  exact ⟨z,x,y,f,iz,t,m,l,r,prepend (Paired.valid false).1 a e iz,
    prepend (Paired.valid true).1 c g iz,a,c,e,g,Paired.synchronized a c (e.trans g.symm)⟩
#print axioms six
end JointThird
