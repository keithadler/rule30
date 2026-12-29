import TenCumulative
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier MixedClock
namespace CountLift.Header.TenFilm.Corner
open Spatial Barrier Interior.Code

theorem subsequence {X : Nat} {xs : List Nat} {f : Nat → List Nat}
    (nz : X≠0) (often : ∀ M, ∃ j, M≤j ∧ 10*between f j≤29*2^j)
    (h : ∀ j, Shape X (stages xs f j++List.replicate (2^j) 0)) (N : Nat) :
    ∃ i, N≤i ∧ ¬Interior.valid (Spatial.orbit X i) := by
  apply unbounded nz _ h N
  intro D
  obtain ⟨j,l,b⟩ := often D
  have : j<2^j := Nat.lt_two_pow_self
  exact ⟨j,by omega⟩

/-- No prescribed schedule. Test any block starting at jump index a. -/
theorem arbitraryBlock {X a n : Nat} (nz : X≠0)
    (excess : 27*age X a+117*X.log2+1750<350*n)
    (attempt : ∀ i, i<n → immediate X (a+i)) :
    ∃ i, i<n ∧ ¬Interior.valid (Spatial.orbit X (a+i)) := by
  have row (i : Nat) : Spatial.orbit X (a+i)=Spatial.orbit (iter F (age X a) X) i := by
    rw [Interior.shift,evolve X a]
  obtain ⟨i,l,b⟩ := immediateFailure (t:=age X a) (n:=n) nz (by omega) (by omega) (by omega)
    (fun i hi => by unfold immediate;rw [← row];exact attempt i hi)
  exact ⟨i,l,by rwa [row]⟩

theorem necessary {X a n : Nat} (nz : X≠0)
    (ok : ∀ i, passes (Spatial.orbit X i))
    (attempt : ∀ i, i<n → immediate X (a+i)) :
    350*n≤27*age X a+117*X.log2+1750 := by
  apply Nat.le_of_not_gt
  intro excess
  obtain ⟨i,_,bad⟩ := arbitraryBlock nz excess attempt
  exact bad ((Interior.exactTest _).mpr (ok _))

#print axioms subsequence
#print axioms arbitraryBlock
#print axioms necessary
end CountLift.Header.TenFilm.Corner
