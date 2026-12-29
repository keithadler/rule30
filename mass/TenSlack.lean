import BurstBound
import TenMargin
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier MixedClock
namespace CountLift.Header.TenFilm.Corner
open Spatial Barrier Interior.Code
set_option maxHeartbeats 2200000

def den (ys : List Nat) := 35^zeroRuns ys*15^bursts ys
def num (ys : List Nat) := 62^zeroRuns ys*28^bursts ys

theorem ratio (ys : List Nat) (ne : ys≠[]) : 62*den ys≤35*num ys := by
  have a : 35^zeroRuns ys≤62^zeroRuns ys := Nat.pow_le_pow_left (by decide) _
  have b : 15^bursts ys≤28^bursts ys := Nat.pow_le_pow_left (by decide) _
  unfold den num
  cases h : bursts ys with
  | zero =>
    have z : 0<zeroRuns ys := by
      rcases firstPositive ys with ⟨n,rfl⟩ | ⟨n,i,zs,rfl⟩
      · cases n with
        | zero => exact False.elim (ne rfl)
        | succ n =>
          have e := strip n [] (by simp)
          simp [zeroRuns] at e
          omega
      rw [addBursts,noBursts] at h
      simp [bursts] at h
    obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt z)
    rw [e,Nat.pow_succ',Nat.pow_succ',Nat.pow_zero,Nat.mul_one,Nat.mul_one,
      Nat.mul_left_comm 62]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
  | succ n =>
    rw [Nat.pow_succ',Nat.pow_succ',Nat.mul_left_comm 62,Nat.mul_left_comm 35 (62^_),
      ←Nat.mul_assoc 62,←Nat.mul_assoc 35]
    exact Nat.mul_le_mul a (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _))

/-- The old product has spare time proportional to the product itself. -/
theorem slack {xs ys : List Nat} (same : code (xs++ys)=code xs) :
    den ys*(room (xs++ys))+156*num ys≤num ys*profile xs+156*den ys := by
  have g := grouped same
  rw [← Nat.mul_assoc,← Nat.mul_assoc] at g
  change den ys*base (xs++ys) ≤ num ys*base xs at g
  have lo : room (xs++ys) ≤ base (xs++ys)+156 := by unfold room base scale measure;omega
  have hi : base xs+156≤profile xs := by unfold base profile scale measure weight;omega
  have p := Nat.mul_le_mul_left (den ys) lo
  have q := Nat.mul_le_mul_left (num ys) hi
  rw [Nat.mul_add,Nat.mul_comm _ 156] at p q
  omega

theorem spare {xs ys : List Nat} (same : code (xs++ys)=code xs) (ne : ys≠[]) :
    den ys*weight (code xs) (size (xs++ys)-6+120)≤num ys*profile xs := by
  have e := ratio ys ne
  have g := slack same
  unfold room at g
  rw [same] at g
  have b : den ys≤num ys := by omega
  have c := Nat.mul_le_mul_right (profile xs) b
  unfold profile weight at c g ⊢
  rw [Nat.max_def]
  split
  · rw [←Nat.add_assoc,Nat.mul_add,Nat.mul_comm _ 120]
    omega

  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_max_left _ _)) c

theorem extraZero (ys : List Nat) :
    zeroRuns (ys++[0])=zeroRuns ys ∨ zeroRuns (ys++[0])=zeroRuns ys+1 := by
  induction ys with
  | nil => right;rfl
  | cons a ys ih =>
    cases a with
    | succ a => simpa only [List.cons_append,zeroRuns] using ih
    | zero =>
      cases ys with
      | nil => left;rfl
      | cons b ys =>
        rw [List.cons_append,List.cons_append,zeroRuns,zeroRuns]
        simp only [List.head?_cons]
        rw [List.cons_append] at ih
        cases b <;> simp only [Option.some.injEq,Nat.succ_ne_zero,↓reduceIte] <;> omega

theorem addPos (ys : List Nat) (a : Nat) :
    zeroRuns (ys++[a+1])=zeroRuns ys := by
  induction ys with
  | nil => rfl
  | cons b ys ih =>
    cases b with
    | succ b => exact ih
    | zero =>
      cases ys with
      | nil => rfl
      | cons b ys =>
        rw [List.cons_append,List.cons_append,zeroRuns,zeroRuns]
        rw [List.cons_append] at ih
        simp only [List.head?_cons,ih]
        rfl

/-- The final jump need not pass its signature test. -/
theorem blind {xs ys : List Nat} {a : Nat} (same : code (xs++ys)=code xs)
    (seen : departure (Spatial.orbit (code xs) (xs++ys).length)=6*a+6) :
    den (ys++[a])*weight (code xs) (size (xs++ys)-6+(6*a+10)) ≤
    num (ys++[a])*profile xs := by
  have e := sizeAge ((stalled _ _).mp same)
  have old := TenFilm.grouped same
  rw [←Nat.mul_assoc,←Nat.mul_assoc] at old
  change den ys*profile (xs++ys)≤num ys*profile xs at old
  unfold profile at old
  rw [same] at old
  cases a with
  | zero =>
    by_cases n : ys=[]
    · subst ys
      simp [den,num,zeroRuns,bursts,profile,weight]
      omega
    have ok : den ys*weight (code xs) (size (xs++ys)-6+10)≤num ys*profile xs := by
      refine Nat.le_trans (Nat.mul_le_mul_left _ ?_) (spare same n)
      unfold weight;omega
    unfold den num
    rw [addBursts,show bursts [0]=0 by rfl,Nat.add_zero]
    rcases extraZero ys with h|h
    · rw [h];exact ok
    rw [h,Nat.pow_succ',Nat.pow_succ',Nat.mul_assoc 35,Nat.mul_assoc 35,Nat.mul_assoc 62,Nat.mul_assoc 62]
    exact Nat.le_trans (Nat.mul_le_mul_left 35 ok) (Nat.mul_le_mul_right _ (by decide))
  | succ a =>
    have u := oneJump (Interior.Code.start (selfRun xs)).2 (xs++ys).length
    rw [age,seen,← show size (xs++ys)-6=age (code xs) (xs++ys).length by omega,
      show 6*(a+1)+6+4=6*(a+1)+10 by omega] at u
    unfold den num
    rw [addPos,addBursts,show bursts [a+1]=1 by simp [bursts],Nat.pow_succ',Nat.pow_succ',
      Nat.mul_left_comm _ 15,Nat.mul_left_comm _ 28,Nat.mul_assoc 15,Nat.mul_assoc 28,
      Nat.mul_left_comm 15]
    refine Nat.le_trans (Nat.mul_le_mul_left (den ys) u) ?_
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left 28 old

#print axioms spare
#print axioms blind
end CountLift.Header.TenFilm.Corner
