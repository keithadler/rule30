import PairedBlocks

open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier MixedClock GapBalance
namespace FactorGrowth
set_option maxHeartbeats 3000000

/-- Each N-block sees at most one translate of the same short pattern.
Offset zero puts its last symbol immediately before the window.
Offsets smaller than w clip the beginning, and the end may also be clipped. -/
def Sparse (f : Nat → Nat) (R N w : Nat) :=
  ∃ pattern : Nat → Nat, ∀ i, i≤R → ∃ offset, offset<N+w ∧
    ∀ a, a<N → f (i+a) =
      if offset≤a+w ∧ a<offset then pattern (a+w-offset) else 0

theorem few {f : Nat → Nat} {R N w : Nat}
    (small : w≤N/10) (one : Sparse f R N w) :
    ¬Rich f R N (N+N/10+1) := by
  obtain ⟨pattern,h⟩ := one
  rintro ⟨u,l,d⟩
  have rep (i : Nat) : ∃ offset, i<N+N/10+1 →
      offset<N+w ∧ ∀ a, a<N → f (u i+a) =
        if offset≤a+w ∧ a<offset then pattern (a+w-offset) else 0 := by
    by_cases e : i<N+N/10+1
    · obtain ⟨x,r,p⟩ := h (u i) (l i e)
      exact ⟨x,fun _ => ⟨r,p⟩⟩
    exact ⟨0,fun p => False.elim (e p)⟩
  let g := fun i => Classical.choose (rep i)
  have ok (i : Nat) (hi : i<N+N/10+1) := Classical.choose_spec (rep i) hi
  obtain ⟨i,j,lt,le,e⟩ := collide (N+w) g (fun k hk => (ok k (by omega)).1)
  apply d i j lt (by omega)
  intro a ha
  have x := (ok i (by omega)).2 a ha
  have y := (ok j (by omega)).2 a ha
  unfold g at e
  rw [x,y,e]

/-- No periodicity of the spacing is assumed. -/
theorem sparse_failure {y t K N w : Nat} {f : Nat → Nat} (nz : y≠0)
    (bits : ∀ i, f i≤1) (cap : y.log2+t≤44*K) (size : 80*(K+1)≤N)
    (small : w≤N/10) (one : Sparse f (23*N/10) N w) :
    ¬Orders y t (33*N/10) f :=
  paired_failure nz bits cap size (few small one)

#print axioms sparse_failure
end FactorGrowth
