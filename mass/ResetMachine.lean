import GapMemory
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Adjacent
namespace MixedClock

/-- An autonomous machine outputs one gap and advances once at each
reset. Only the portion of its run through B is constrained. -/
def FitsRun (y t B M : Nat) (state next out : Nat → Nat) :=
  ∀ i, atGap y t i≤B → state i<M ∧ gap y (atGap y t i)=out (state i) ∧
    state (i+1)=next (state i)

/-- Matching the first M+1 state visits forces a repeated state.
The two corresponding trace tails must disagree before B+11. -/
theorem machine_deadline {y t M : Nat} (nz : y≠0) (z : readBit y t=false)
    {state next out : Nat → Nat}
    (run : FitsRun y t (y.log2+2*(t+10*M)) M state next out) :
    ¬SurvivesTo y (y.log2+2*(t+10*M)+11) := by
  intro live
  have cap (i : Nat) (l : i≤M) : atGap y t i≤t+10*M := by
    have := span y t i
    omega
  obtain ⟨i,j,l,h,eq⟩ := collide M state (fun u e => (run u (by have := cap u e; omega)).1)
  have high := cap j h
  have lt : atGap y t i<atGap y t j := by
    have hh := (span y (atGap y t i) (j-i)).1
    rw [← joinGap y t i,show i+(j-i)=j by omega] at hh
    omega
  have za := zeroAt z i (survivesTo_mono (by omega) live)
  have zb := zeroAt z j (survivesTo_mono (by omega) live)
  obtain ⟨n,e,b,ne⟩ := splitGap nz lt za zb (survivesTo_mono (by omega) live)
  have o := offset e
  rw [← joinGap y t j n] at b
  rw [← joinGap y t i n,← joinGap y t j n] at o ne
  have bounds (u m : Nat) (le : m≤n) (bound : atGap y t (u+n)≤y.log2+2*(t+10*M)) :
      atGap y t (u+m)≤y.log2+2*(t+10*M) := by
    have a := (span y (atGap y t (u+m)) (n-m)).1
    rw [← joinGap y t (u+m),show u+m+(n-m)=u+n by omega] at a
    omega
  have left := fun m (le : m≤n) => run (i+m) (bounds i m le (by omega))
  have right := fun m (le : m≤n) => run (j+m) (bounds j m le (by omega))
  have sync (m : Nat) (le : m≤n) : state (i+m)=state (j+m) := by
    induction m with
    | zero => exact eq
    | succ m ih =>
      rw [← Nat.add_assoc,← Nat.add_assoc j,(left m (by omega)).2.2,
        (right m (by omega)).2.2,ih (by omega)]
  apply ne
  rw [(left n (by omega)).2.1,(right n (by omega)).2.1,sync n (by omega)]

theorem no_machine {y : Nat} (live : Immortal y) (t M : Nat) (z : readBit y t=false)
    (state next out : Nat → Nat) :
    ¬FitsRun y t (y.log2+2*(t+10*M)) M state next out :=
  fun run => machine_deadline (nonzero live) z run (live _)

#print axioms machine_deadline
end MixedClock
