import PhaseInduction
import PhaseBounds
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier
namespace Frame80

/-- A high-load row must be paid for by a specific unmatched survivor
among the two representatives, at the same absolute deadline. -/
theorem witness {n H b u : Nat} (lo : 52≤n) (long : n≤H)
    (room : 225≤b) (time : b+113≤n+42+H) (late : 374≤n+42+H)
    (lane : Lane n H u (b%2))
    (bad : (b%2=0 ∧ 7*n+267+30*5072≤30*b ∧ n<3*loadAt n H u) ∨
      (∃ N, N<n ∧ N+5073≤b ∧ n<2*loadAt n H u+N)) :
    ∃ k h y, 233≤k ∧ k≤b+6 ∧ k%2=b%2 ∧ h∈reps ∧ Residual k h y ∧
      SurvivesTo y (n+42+H-k) := by
  apply Classical.byContradiction
  intro none
  have screen : Screen b (n+42+H) := ⟨room,late,time,fun k low hi par h rep y r s =>
    none ⟨k,h,y,low,hi,par,rep,r,s⟩⟩
  obtain ⟨even,any⟩ := cover_counts (screen_cover screen) (Nat.le_refl _) lo long lane
  rcases bad with ⟨p,large,ex⟩ | ⟨N,small,large,ex⟩
  · exact Nat.not_lt_of_ge (even p large) ex
  · exact Nat.not_lt_of_ge (any N small large) ex

/-- A counterexample to mass divergence produces an unmatched permanent
seed, so the two induction bases suffice even without a common deadline. -/
theorem failure_iff : ¬MassDiverges ↔
    ∃ k h y, 233≤k ∧ h∈reps ∧ Residual k h y ∧ Adjacent.Immortal y := by
  constructor
  · intro fail
    apply Classical.byContradiction
    intro none
    have ok (p : Nat) : NoResidual p := fun k lo _ h rep y r live =>
      none ⟨k,h,y,lo,rep,r,live⟩
    exact fail (residual_mass.mp ⟨ok _,ok _⟩)
  · rintro ⟨k,h,y,_,_,_,live⟩ md
    obtain ⟨D,kill⟩ := finite_seeds_terminate_iff_mass_diverges.mpr md y
    exact kill (live D)
#print axioms witness
#print axioms failure_iff
end Frame80
