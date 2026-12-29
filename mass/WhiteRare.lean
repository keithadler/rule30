import WhiteCover
import WhiteLimit
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
namespace DiagonalLedger

def remaining (n : Nat) := whitePrefixes n 7 33110

theorem avoidCover {X n : Nat} (r : X%65536=33110)
    (avoid : ∀ j, 0<j → j≤n+6 → white (iter F j X)=false) :
    X%2^(16+n) ∈ remaining n := by
  have a := contains (Y:=X) (n:=n) (t:=7) (fun j l h => avoid j (by omega) (by omega))
  change X%2^(16+n) ∈ whitePrefixes n 7 (X%65536) at a
  rw [r] at a
  exact a

theorem rate (n : Nat) : 500^n*(remaining n).length ≤ 733^n*397 := by
  have h := upper n 7 33110 (by decide)
  rw [show score (iter F 7 33110%512)=397 by decide +kernel] at h
  exact h

theorem rare (k : Nat) (n : Nat) (big : 3*(k+9)≤n) :
    2^k*(remaining n).length ≤ 2^n := by
  have h (m : Nat) : 2^m*733^(3*m) ≤ 1000^(3*m) := by
    rw [Nat.pow_mul,Nat.pow_mul,←Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have d : 2^(k+9)*733^n≤1000^n := by
    have q := Nat.mul_le_mul (h (k+9)) (Nat.pow_le_pow_left (show 733≤1000 by decide) (n-3*(k+9)))
    rwa [Nat.mul_assoc,←Nat.pow_add,←Nat.pow_add,Nat.add_sub_of_le big] at q
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (show 0<500 by decide) (n:=n))
  rw [Nat.mul_left_comm,←Nat.mul_pow]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (rate n)) ?_
  rw [←Nat.mul_assoc,Nat.mul_right_comm]
  rw [Nat.pow_add] at d
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (2^k)
    (show 397≤2^9 by decide))) d

#print axioms rare
#print axioms avoidCover


/-- An immortal seed would have to be the same natural number in every
sufficiently long list, even as the density of these lists goes to zero. -/
theorem stable {X : Nat} (r : X%65536=33110) (live : Adjacent.Immortal X)
    (n : Nat) (size : X<2^(16+n)) : X ∈ remaining n := by
  have h : ∀ j, 0<j → j≤n+6 → white (iter F j X)=false := by
    intro j p _
    cases e : white (iter F j X) with
    | false => rfl
    | true => exact False.elim (whiteRejects p e (live _))
  have a := avoidCover r h
  rwa [Nat.mod_eq_of_lt size] at a

theorem viaRare (test : ∀ N : Nat, ∃ n, N≤n ∧ ∀ X ∈ remaining n,
    X%65536=33110 → 2^20≤X%2^47 → 2^36≤X%2^64 →
    ∃ j, n+6<j ∧ white (iter F j X)=true) : MassDiverges := by
  apply viaGap36
  intro X r a b
  obtain ⟨n,lo,testAt⟩ := test (X.log2+1)
  have sz : X<2^(16+n) := Nat.lt_of_lt_of_le (Nat.lt_log2_self)
    (Nat.pow_le_pow_right (by decide) (by omega))
  by_cases early : ∃ j, 0<j ∧ j≤n+6 ∧ white (iter F j X)=true
  · obtain ⟨j,l,_,p⟩ := early
    exact ⟨j,l,p⟩
  have ok : ∀ j, 0<j → j≤n+6 → white (iter F j X)=false := by
    intro j p l
    cases e : white (iter F j X) with
    | false => rfl
    | true => exact False.elim (early ⟨j,p,l,e⟩)
  have m := avoidCover r ok
  rw [Nat.mod_eq_of_lt sz] at m
  obtain ⟨j,p,h⟩ := testAt X m r a b
  exact ⟨j, by omega,h⟩

#print axioms viaRare
#print axioms stable
end DiagonalLedger
