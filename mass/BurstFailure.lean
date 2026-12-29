import DoublingMix
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier MixedClock
namespace CountLift.Header.TenFilm
open Spatial Barrier Interior.Code
set_option maxHeartbeats 3000000

def Shape (X : Nat) (xs : List Nat) :=
  ∀ i (lt : i<xs.length), departure (Spatial.orbit X i)=6*xs[i]+6

theorem closeRun {X xs} (shape : Shape X xs) (all : Good X (xs.length+1)) :
    run X xs := by
  obtain ⟨ys,l,r⟩ := realize (X:=X) (n:=xs.length)
    (fun i hi => (Interior.exactTest _).mp (all i (by omega)))
  have e : xs=ys := by
    apply List.ext_getElem l.symm
    intro i a b
    have := shape i a
    have := (branch r i b).2
    omega
  rwa [e]

theorem miss {X j : Nat} {xs : List Nat} {f : Nat → List Nat}
    (fit : FitsBetween f) (wide : 3*X.log2+400≤2^j) (past : 2*size xs≤2^j)
    (shape : Shape X (stages xs f (j+1))) :
    ∃ i, i≤(stages xs f (j+1)).length ∧ ¬Interior.valid (Spatial.orbit X i) := by
  apply Classical.byContradiction
  intro no
  exact mixedDeadline fit wide past (closeRun shape (fun i l =>
    Classical.byContradiction (fun e => no ⟨i,by omega,e⟩)))

theorem manyImmediate {Y n : Nat} (h : ∀ i, i<n →
    immediate Y i ∧ Interior.valid (Spatial.orbit Y i)) : Ten Y (10*n) := by
  induction n generalizing Y with
  | zero => intro i l;omega
  | succ n ih =>
    obtain ⟨d,ok⟩ := h 0 (by omega)
    change departure Y=6 at d
    have b := ih (Y:=jump Y) (fun i l => h (i+1) (by omega))
    rw [jump,d] at b
    intro i l
    by_cases a : i<10
    · exact tenBlock ((Interior.exactTest _).mp ok) d i a
    have f := b (i-10) (by omega)
    rwa [reading,show 6+4+(i-10)=i by omega,show (i-10)%10=i%10 by omega] at f

/-- This block may begin at any age and needs no acceptance outside it. -/
theorem localMiss {X t n : Nat} (nz : X≠0)
    (wide : 3*X.log2+400≤n) (soon : 2*t≤25*n)
    (attempt : ∀ i, i<n → immediate (iter F t X) i) :
    ∃ i, i<n ∧ ¬Interior.valid (Spatial.orbit (iter F t X) i) := by
  apply Classical.byContradiction
  intro no
  have h := manyImmediate (Y:=iter F t X) (n:=n) (fun i l =>
    ⟨attempt i l,Classical.byContradiction (fun bad => no ⟨i,l,bad⟩)⟩)
  have := stretch nz h
  unfold weight at *
  omega

#print axioms miss
#print axioms localMiss
end CountLift.Header.TenFilm
