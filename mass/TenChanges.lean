import TenStretch
import InteriorStop
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier MixedClock
namespace CountLift.Header.TenFilm
open Spatial Barrier Interior.Code
set_option maxHeartbeats 3000000

/-- Between two jumps with intervening sixes, there is a possibly empty
run of immediate tens followed by one jump. -/
theorem pair {Y n : Nat} (nz : Y≠0) (ok : Good Y n) :
    75*weight Y (age Y (n+1)) ≤ 248*weight Y (anchor Y n) := by
  have := oneJump nz n
  have := trailing nz ok
  omega

theorem accumulated {Y n : Nat} (nz : Y≠0) (ok : Good Y n) :
    75^changes Y n*weight Y (anchor Y n) ≤ 248^changes Y n*weight Y 0 := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have prev : Good Y n := fun i l => ok i (by omega)
    specialize ih prev
    rw [changes,anchor]
    split
    · exact ih
    rw [Nat.pow_succ,Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_left _ (pair nz prev)) ?_
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ ih

theorem necessary {Y n : Nat} (nz : Y≠0) (ok : Good Y n) :
    75^changes Y n*(35*weight Y (age Y n)) ≤ 248^changes Y n*(62*weight Y 0) := by
  refine Nat.le_trans (Nat.mul_le_mul_left _ (trailing nz ok)) ?_
  rw [Nat.mul_left_comm,Nat.mul_left_comm (248^_) 62]
  exact Nat.mul_le_mul_left 62 (accumulated nz ok)

theorem fails {Y n : Nat} (nz : Y≠0)
    (slow : 248^changes Y n*(62*weight Y 0)<75^changes Y n*(35*weight Y (age Y n))) :
    ∃ i, i<n ∧ ¬Interior.valid (Spatial.orbit Y i) := by
  apply Classical.byContradiction
  intro no
  exact Nat.not_lt_of_ge (necessary (n:=n) nz
    (fun i l => Classical.byContradiction (fun f => no ⟨i,l,f⟩))) slow

theorem accepted {X xs} (ok : run X xs) : Good X xs.length :=
  fun i l => (Interior.exactTest _).mpr (branch ok i l).1

theorem changes_eq {X xs} (ok : run X xs) :
    changes X xs.length=(xs.filter (fun a => decide (0<a))).length := by
  suffices ∀ n, n≤xs.length → changes X n=((xs.take n).filter (fun a => decide (0<a))).length by
    simpa using this _ (Nat.le_refl _)
  intro n h
  induction n with
  | zero => simp [changes]
  | succ n ih =>
    have l : n<xs.length := by omega
    have d := (branch ok n l).2
    rw [changes,ih (by omega),List.take_add_one,List.getElem?_eq_getElem l,Option.toList_some,List.filter_append,
      List.length_append]
    by_cases p : 0<xs[n]
    · simp [show ¬immediate X n by unfold immediate;omega,p]
    simp [show immediate X n by unfold immediate;omega,p]

#print axioms fails
#print axioms changes_eq
end CountLift.Header.TenFilm
