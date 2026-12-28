import ChainSquare
import ChainRange
import ReverseCut
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Frame80 MixedClock Adjacent FiniteTransfer
namespace ChainPrefix

/-- The four-row pattern fails throughout the tested range. -/
theorem break317 {i h H : Nat} (lo : 233≤i) (hi : i≤317) (head : h∈reps)
    (late : 232≤H) : ¬Square i h H := by
  rintro ⟨x,_,_,_,⟨⟨nz,k,top,low,s⟩,tr⟩,_⟩
  by_cases small : i≤264
  · exact PackedHeads.through264 lo small head x nz k top low (survivesTo_mono (by omega) s)
  exact through317 (by omega) hi head top tr (survivesTo_mono late s)

theorem aligned {y k h : Nat} (wide : 99≤k) (row : PhaseStep.Row k h y) (live : Immortal y)
    (head : h∈reps) {i : Nat} (late : k+8062≤i) (phase : i%8=k%8) :
    ∃ D Y, 150≤D ∧ D≤158 ∧ D%2=0 ∧ Fan i h D Y := by
  apply fan live (by rw [row.2.2.1]; omega) (by rw [row.2.2.1]; omega)
  have sub : reps.all (fun v => decide (v ∈ HeadBand.s100)) = true := by decide +kernel
  have mem := of_decide_eq_true (List.all_eq_true.mp sub _ head)
  have turns (n : Nat) : Rule30LateTwins.iterR (8*n) h=h := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show 8*(n+1)=8*n+8 by omega,Rule30LateTwins.iterR_add,ih]
      exact of_decide_eq_true (List.all_eq_true.mp cycle _ mem)
  rw [headAt,row.2.2.1,show i-99=k-99+(i-k) by have := row.2.2.2.2; omega,
    Rule30LateTwins.iter_F_shiftRight,row.2.2.2.2,show i-k=8*((i-k)/8) by omega,turns]

theorem block_square_iff : MassDiverges ↔
    ∀ h∈reps, ∀ p, p<8 → ∀ M, ∃ i H, M≤i ∧ i%8=p ∧ ¬Square i h H := by
  constructor
  · intro md h _ p hp M
    let i := 8*M+p
    obtain ⟨H,ok⟩ := stabilize (2^(i+1))
    refine ⟨i,H,by unfold i; omega,by unfold i; omega,?_⟩
    rintro ⟨x,_,_,_,⟨⟨_,size,_,_,surv⟩,_⟩,_⟩
    have live := ok x (by rw [← size]; exact Nat.lt_log2_self) surv
    obtain ⟨D,dead⟩ := finite_seeds_terminate_iff_mass_diverges.mpr md x
    exact dead (live D)
  intro test
  apply Classical.byContradiction
  intro bad
  obtain ⟨k,h,y,wide,head,res,_,live⟩ := frontier265.mp bad
  obtain ⟨i,H,late,phase,no⟩ := test h head (k%8) (by omega) (k+8062)
  obtain ⟨D,Y,lo,_,even,all⟩ := aligned (by omega) res.1 live head late phase
  exact no (square (by omega) head lo even all H)
#print axioms block_square_iff
#print axioms break317
end ChainPrefix
