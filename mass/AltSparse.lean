import AltCharge
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier MixedClock
namespace CountLift.Header.AltFilm
open Spatial Barrier
set_option maxHeartbeats 1600000

theorem comparison (m : Nat) : (m+12)*650^m ≤ 12*714^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ',show 714^(m+1)=714*714^m from Nat.pow_succ',←Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_right _ (show (m+1+12)*650≤714*(m+12) by omega)) ?_
    rw [Nat.mul_assoc,Nat.mul_left_comm 12]
    exact Nat.mul_le_mul_left 714 ih

theorem sizeLimit {q A D n : Nat}
    (h : 357^(q+1)*D ≤ 650^(q+1)*A) (g : 4*n≤D)
    (sparse : 2^q≤2*n) (late : 24*2^(12*A)*A<n) : False := by
  have e : (q+13)*D ≤ 24*2^q*A := by
    let m := q+1
    have e := Nat.le_trans (Nat.mul_le_mul_left (m+12) h)
      (by rw [← Nat.mul_assoc];exact Nat.mul_le_mul_right _ (comparison m) :
        (m+12)*(650^m*A)≤12*714^m*A)
    change (m+12)*(357^m*D) ≤ _ at e
    rw [Nat.mul_left_comm,show 714=357*2 by decide,Nat.mul_pow,
      Nat.mul_left_comm 12,Nat.mul_assoc] at e
    have c := Nat.le_of_mul_le_mul_left e (Nat.pow_pos (by decide))
    unfold m at c
    rwa [Nat.pow_succ',← Nat.mul_assoc] at c
  have h : (q+13)*(4*n) ≤ 24*(2*n)*A :=
    Nat.le_trans (Nat.mul_le_mul_left _ g) (Nat.le_trans e
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 24 sparse)))
  rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_right_comm 48] at h
  have l := Nat.le_of_mul_le_mul_right h (by omega : 0<n)
  have p := Nat.pow_le_pow_right (by decide : 0<2) (show q≤12*A by omega)
  have le := Nat.le_trans e (Nat.mul_le_mul_right (A) (Nat.mul_le_mul_left 24 p))
  have := Nat.mul_le_mul_right (D) (by omega : 1≤q+13)
  omega

theorem failure {X n B : Nat} (nz : X≠0) (pos : 0<B)
    (sparse : 2^spent B X n≤2*n)
    (late : 24*2^(12*W B X 0)*W B X 0<n) :
    ∃ i, i<n ∧ ¬Interior.valid (Spatial.orbit X i) := by
  apply Classical.byContradiction
  intro no
  have ok : TenFilm.Good X n := fun i l => Classical.byContradiction (fun h => no ⟨i,l,h⟩)
  apply sizeLimit (necessaryCharge nz pos ok) _ sparse late
  have := Interior.growth X n
  unfold W weight
  omega

theorem spent_add (B X a n : Nat) :
    spent B X (a+n)=spent B X a+spent B (Spatial.orbit X a) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [←Nat.add_assoc,spent,ih,spent,Nat.add_assoc]
    unfold fee k
    rw [Interior.shift]

#print axioms failure
end CountLift.Header.AltFilm

namespace CountLift.Header.AltFilm
open Spatial Barrier

theorem nonzero {X : Nat} (h : Interior.valid X) : X≠0 := by
  intro z
  subst X
  have p := (Interior.exactTest 0).mp h
  exact (show ¬SurvivesTo 0 2 by decide +kernel)
    (survivesTo_mono (by omega) ((pass_iff (by rfl : readBit 0 0=false)).mp p))

/-- There is no restriction on the locations of the exceptional jumps. -/
theorem arbitrarilyLate {B X : Nat} (pos : 0<B)
    (rare : ∀ N, ∃ n, N≤n ∧ 2^spent B X n≤n) (a : Nat) :
    ∃ i, a≤i ∧ ¬Interior.valid (Spatial.orbit X i) := by
  by_cases v : Interior.valid (Spatial.orbit X a)
  · let Z := Spatial.orbit X a
    let bound := 24*2^(12*W B Z 0)*W B Z 0
    obtain ⟨n,lo,h⟩ := rare (2*a+bound+1)
    have c := spent_add B X a (n-a)
    rw [Nat.add_sub_of_le (by omega : a≤n)] at c
    have e := Nat.pow_le_pow_right (by decide : 0<2)
      (show spent B (Spatial.orbit X a) (n-a)≤spent B X n by omega)
    obtain ⟨j,_,bad⟩ := failure (n:=n-a) (nonzero v) pos (by omega) (by unfold bound Z at lo;omega)
    exact ⟨a+j,by omega,by rwa [Interior.shift]⟩
  exact ⟨a,Nat.le_refl _,v⟩

theorem noSurvivor {B X : Nat} (pos : 0<B)
    (rare : ∀ N, ∃ n, N≤n ∧ 2^spent B X n≤n) :
    ¬∀ i, passes (Spatial.orbit X i) := by
  intro all
  obtain ⟨i,_,bad⟩ := arbitrarilyLate pos rare 0
  exact bad ((Interior.exactTest _).mpr (all i))

#print axioms arbitrarilyLate
#print axioms noSurvivor
end CountLift.Header.AltFilm
