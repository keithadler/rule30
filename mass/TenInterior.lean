import TenSlack
import BurstFailure
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier MixedClock
namespace CountLift.Header.TenFilm.Corner
open Spatial Barrier Interior.Code

/-- The unused part of the grouped bound at any allowance above 20 tends to infinity
along any hypothetical infinite continuation of a fixed seed. -/
theorem growing {B : Nat} (big : 21≤B) {xs ys : List Nat} {d : Nat}
    (same : code (xs++ys)=code xs) (late : (d+1)*base xs≤10*ys.length) :
    den ys*measure B (code xs) (size (xs++ys)-6+d)≤num ys*measure B (code xs) (size xs-6) := by
  have h := grouped same
  rw [←Nat.mul_assoc,←Nat.mul_assoc] at h
  change den ys*base (xs++ys)≤num ys*base xs at h
  have a : (d+1)*base xs≤base (xs++ys) := by
    have b := duration xs ys
    have p : 6≤size xs := by rw [sizeAge (selfRun xs)];omega
    unfold base scale measure at *
    omega
  have p : 0<base xs := by unfold base scale measure;omega
  have l : den ys*(d+1)≤num ys := by
    apply Nat.le_of_mul_le_mul_right _ p
    rw [Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ a) h
  rw [Nat.mul_add,Nat.mul_one] at l
  have b : den ys≤num ys := by omega
  have gap : den ys*(B-20+d)≤num ys*(B-20) := by
    have g := Nat.mul_le_mul_right (B-21) b
    rw [show B-20=B-21+1 by omega,Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.mul_one]
    omega
  have hi : base xs+(B-20)≤measure B (code xs) (size xs-6) := by
    unfold base scale measure;omega
  have lim := Nat.mul_le_mul_left (num ys) hi
  rw [Nat.mul_add] at lim
  by_cases short : size (xs++ys)-6+d≤(code xs).log2+B
  · exact Nat.mul_le_mul b (by unfold measure;omega)
  have e : measure B (code xs) (size (xs++ys)-6+d) ≤ base (xs++ys)+(B-20+d) := by
    unfold base scale measure
    rw [same]
    omega
  refine Nat.le_trans (Nat.mul_le_mul_left _ e) ?_
  rw [Nat.mul_add]
  exact Nat.le_trans (Nat.add_le_add h gap) lim

theorem infiniteMargin {B : Nat} (big : 21≤B) {xs : List Nat}
    (live : ∀ i, passes (Spatial.orbit (code xs) i)) (d n : Nat)
    (late : (d+1)*base xs≤10*n) :
    ∃ ys : List Nat, ys.length=n ∧ code (xs++ys)=code xs ∧
      den ys*measure B (code xs) (size (xs++ys)-6+d)≤num ys*measure B (code xs) (size xs-6) := by
  obtain ⟨us,m,u⟩ := realize (n:=xs.length+n) (fun i _ => live i)
  have split := List.take_append_drop xs.length us
  rw [← split] at u
  have eq := unique (trim u) (selfRun xs) (by simp [m])
  rw [eq] at u
  have same := (stalled _ _).mpr u
  have l : (us.drop xs.length).length=n := by simp [m]
  exact ⟨_,l,same,growing big same (by rwa [l])⟩
/-- No restrictions on earlier or later jumps. -/
theorem localFailure {X t n : Nat} (nz : X≠0)
    (wide : 54*X.log2+444<25*n) (soon : 2*t≤25*n)
    (attempt : ∀ i, i<n → immediate (iter F t X) i) :
    ∃ i, i<n ∧ ¬Interior.valid (Spatial.orbit (iter F t X) i) := by
  apply Classical.byContradiction
  intro no
  have h := manyImmediate (Y:=iter F t X) (n:=n) (fun i l =>
    ⟨attempt i l,Classical.byContradiction (fun bad => no ⟨i,l,bad⟩)⟩)
  by_cases e : 20*((X.log2+t)/175)+20≤t
  · have := sharpSlope nz e h
    omega
  have := topBound nz h
  omega

#print axioms localFailure
#print axioms growing
#print axioms infiniteMargin
end CountLift.Header.TenFilm.Corner
