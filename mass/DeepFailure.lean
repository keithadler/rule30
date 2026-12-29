import GapOrbit
import DeepRate
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier MixedClock CountLift.Header.Spatial
namespace DiagonalLedger
set_option maxHeartbeats 1600000
theorem finitePass {Y m : Nat} (z : readBit Y 0=false)
    (ok : ∀ i, i<m → passes (orbit Y i)) : SurvivesTo Y (10*m+1) := by
  induction m generalizing Y with
  | zero => change ((!readBit Y 0) && true) = true;rw [z];rfl
  | succ m ih =>
    have o : passes Y := ok 0 (by omega)
    obtain ⟨pre,ez⟩ := bridge o
    have live := ih ez (fun i l => ok (i+1) (by omega))
    apply survivesTo_mono (show 10*(m+1)+1≤departure Y+4+(10*m+1) by have := o.1;omega)
    unfold SurvivesTo
    rw [trace_add]
    exact (OddDescent.glue _ pre (trace (jump Y) (10*m+1)) live
      (by intro e;have h := trace_length (jump Y) (10*m+1);rw [e] at h;simp at h)).1

theorem failure {Y a n : Nat} (nz : Y≠0) (z : readBit Y 0=false)
    (lo : Y.log2+1<a) (l : 12≤a)
    (short : ∀ i, n≤i → i≤n+2 →
      5*net Y a i (width Y a n)+3*(Y.log2+a : Nat)+25<2*(n : Int)) :
    ∃ j, 10*j<a+n+2 ∧ ¬passes (orbit Y j) := by
  apply Classical.byContradiction
  intro no
  have ok : ∀ i, i<(a+n+11)/10 → passes (orbit Y i) :=
    fun i h => Classical.byContradiction (fun e => no ⟨i,by omega,e⟩)
  obtain ⟨i,p,q,e⟩ := deep (n:=n) nz lo l (survivesTo_mono (by omega) (finitePass z ok))
  exact (Int.not_lt_of_ge e) (short i p q)
#print axioms failure
end DiagonalLedger
