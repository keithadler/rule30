import Frontier265
import ForkScreen
import ResetMachine
import MixedSchedule
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Adjacent MixedClock
namespace Frame80

/-- A candidate at this frontier has arbitrary local branching, even
after restricting the starting phase. No expansion schedule describes
a tail. Both assertions have finite deadlines. -/
def MixedConditions (y : Nat) : Prop :=
  (∀ s p n, 0<p → Fork y s p n (limit y.log2 s p n)) ∧
  (∀ t M, readBit y t=false → ∀ state next out,
    ¬FitsRun y t (y.log2+2*(t+10*M)) M state next out) ∧
  (∀ t (w : Nat → Word), Expansion w →
    ¬Tracks y t (62*max (y.log2+t) (max (w 0).length (w 1).length)) w)

theorem mixed_conditions {y : Nat} (live : Immortal y) : MixedConditions y := by
  refine ⟨fun s p n pos => fork_window (nonzero live) s p n pos (live _),
    fun t M z => no_machine live t M z,?_⟩
  intro t w rule
  exact expansion_bound rule (nonzero live) (by omega) (by omega) (by omega)

theorem mixed_frontier : ¬MassDiverges ↔
    ∃ k h y, 265≤k ∧ h∈reps ∧ Residual k h y ∧ ResetConditions k y ∧
      MixedConditions y ∧ Immortal y := by
  rw [frontier265]
  constructor
  · rintro ⟨k,h,y,l,a,b,c,f⟩
    exact ⟨k,h,y,l,a,b,c,mixed_conditions f,f⟩
  · rintro ⟨k,h,y,l,a,b,c,_,f⟩
    exact ⟨k,h,y,l,a,b,c,f⟩
#print axioms mixed_frontier
#print axioms Frame80.block_iff
#print axioms MixedClock.mixed_deadline
end Frame80
