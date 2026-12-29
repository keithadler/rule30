import GapOrbit
import DeepRate
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier MixedClock CountLift.Header.Spatial
namespace DiagonalLedger
set_option maxHeartbeats 1600000

theorem necessary {Y : Nat} (z : readBit Y 0=false)
    (ok : ∀ i, passes (orbit Y i)) {a : Nat} (lo : Y.log2+1<a) (l : 12≤a) (n : Nat) :
    ∃ i, n≤i ∧ i≤n+2 ∧
      2*(n : Int)≤5*net Y a i (width Y a n)+3*(Y.log2+a : Nat)+25 := by
  have live := (forever z).mpr ok
  exact deep (Adjacent.nonzero live) lo l (live _)

theorem sufficient (test : ∀ Y : Nat, Y≠0 → readBit Y 0=false →
    ∃ a n : Nat, Y.log2+1<a ∧ 12≤a ∧ ∀ i, n≤i → i≤n+2 →
      5*net Y a i (width Y a n)+3*(Y.log2+a : Nat)+25<2*(n : Int)) :
    MassDiverges := by
  apply orbit_mass_iff.mpr
  intro Y z
  apply Classical.byContradiction
  intro no
  have ok : ∀ i, passes (orbit Y i) :=
    fun i => Classical.byContradiction (fun e => no ⟨i,e⟩)
  obtain ⟨a,n,lo,l,h⟩ := test Y (Adjacent.nonzero ((forever z).mpr ok)) z
  obtain ⟨i,p,q,e⟩ := necessary z ok lo l n
  exact (Int.not_lt_of_ge e) (h i p q)
#print axioms necessary
#print axioms sufficient
end DiagonalLedger
