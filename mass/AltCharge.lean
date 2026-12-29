import AltTable
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier MixedClock Rule30PeriodicThreeFive
namespace CountLift.Header.AltFilm
open Spatial Barrier
set_option maxHeartbeats 2000000

def k (X i : Nat) := departure (Spatial.orbit X i)
def last (X : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => if k X i=12 then last X i else i+1

def fee (B X i : Nat) :=
  if k X i=12 then 0 else (k X i+4+B-1)/B

def spent (B X : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => spent B X i+fee B X i

def W (B X i : Nat) := weight X (age X i)+2*B

theorem suffix (X n : Nat) :
    last X n≤n ∧ age X n=age X (last X n)+16*(n-last X n) ∧
    ∀ j, last X n≤j → j<n → k X j=12 := by
  induction n with
  | zero => simp [last]
  | succ n ih =>
    rw [last]
    split
    · rename_i e
      change departure (Spatial.orbit X n)=12 at e
      rw [age,e]
      refine ⟨by omega,by omega,?_⟩
      intro j l b
      by_cases h : j=n
      · rw [h];exact e
      exact ih.2.2 _ l (by omega)
    simp;intro j l b;omega

theorem tailCost {X n : Nat} (nz : X≠0) (ok : TenFilm.Good X n) :
    357*weight X (age X n)≤650*weight X (age X (last X n)) := by
  obtain ⟨l,e,h⟩ := suffix X n
  have p := units (X:=Spatial.orbit X (last X n)) (n:=n-last X n) (by
    intro i hi
    rw [← Interior.shift]
    exact ⟨h _ (by omega) (by omega),ok _ (by omega)⟩)
  rw [evolve] at p
  rw [e]
  exact duration nz p

theorem powerBound {u v B : Nat} (h : 357*v≤650*u) (q : Nat) :
    357^(q+1)*(v+(q+1)*B+2*B) ≤ 650^(q+1)*(u+2*B) := by
  induction q with
  | zero => simp only [Nat.zero_add,Nat.pow_one,Nat.one_mul];omega
  | succ q ih =>
    rw [Nat.pow_succ 357 (q+1),show 650^(q+1+1)=650*650^(q+1) from Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_left _ (show
      357*(v+(q+1+1)*B+2*B)≤650*(v+(q+1)*B+2*B) by rw [Nat.add_mul, Nat.one_mul];omega)) ?_
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ ih

theorem accumulated {X n B : Nat} (nz : X≠0) (pos : 0<B) (ok : TenFilm.Good X n) :
    357^spent B X n*W B X (last X n)≤650^spent B X n*W B X 0 := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have prev : TenFilm.Good X n := fun i l => ok i (by omega)
    specialize ih prev
    rw [last,spent,fee]
    split
    · exact ih
    let q := (k X n+4+B-1)/B
    have upper : k X n+4≤q*B := by
      have le := Nat.mod_lt (k X n+4+B-1) pos
      have e := Nat.div_add_mod (k X n+4+B-1) B
      rw [Nat.mul_comm B] at e
      unfold q;omega
    have p : 0<q := Nat.div_pos (by omega) pos
    have step : 357^q*W B X (n+1)≤650^q*W B X (last X n) := by
      have h := powerBound (B:=B) (tailCost nz prev) (q-1)
      rw [Nat.sub_add_cancel p] at h
      refine Nat.le_trans (Nat.mul_le_mul_left _ ?_) h
      unfold W weight
      rw [age]
      unfold k at upper
      omega
    change 357^(spent B X n+q)*_≤650^(spent B X n+q)*_
    rw [Nat.pow_add,Nat.add_comm (spent B X n) q,Nat.pow_add,Nat.mul_assoc,Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_left _ step) ?_
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ ih

theorem necessaryCharge {X n B : Nat} (nz : X≠0) (pos : 0<B) (ok : TenFilm.Good X n) :
    357^(spent B X n+1)*W B X n≤650^(spent B X n+1)*W B X 0 := by
  have h : 357*W B X n≤650*W B X (last X n) := by
    have := tailCost nz ok
    unfold W;omega
  rw [Nat.pow_succ,Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc]
  refine Nat.le_trans (Nat.mul_le_mul_left _ h) ?_
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (accumulated nz pos ok)
#print axioms necessaryCharge
end CountLift.Header.AltFilm
