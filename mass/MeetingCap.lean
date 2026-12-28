import Meetings
import CutProof
open Ruliology.CellularAutomata
open Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
namespace MassFrontier

/-- Ten common observations suffice to determine the parity of the
starting width. The first common zero is even in each complete trace. -/
theorem meeting_parity {n H u k l : Nat} (h : 10 ≤ H) (a : k < n) (b : l < n)
    (x : Arrives n H u k) (y : Arrives n H u l) : k%2 = l%2 := by
  obtain ⟨x,_,_,_,_,_,_,_,sx,ex⟩ := x
  obtain ⟨y,_,_,_,_,_,_,_,sy,ey⟩ := y
  let r := (n+42-k+1)/2
  obtain ⟨d,small,zero,_⟩ := survivesTo_exists_reset_in_five_even_steps
    (x+2^k) r 1 (by decide) (survivesTo_mono (by unfold r; omega) sx)
  let j := 2*(r+d)-(n+42-k)
  have align : 2*(r+d) = n+42-k+j ∧ j < 10 := by unfold j r; omega
  rw [align.1,iter_F_add,ex,← ey,← iter_F_add] at zero
  by_cases e : k%2=l%2
  · exact e
  have bad := odd_read (h := n+42-l+j) (by omega)
    (survivesTo_mono (by omega) sy)
  unfold readBit at bad
  rw [zero] at bad
  contradiction

theorem load_prefix_cap {n H u b m : Nat} (long : 10 ≤ H) (bound : b ≤ m) (top : m ≤ n)
    (empty : ∀ k, k < b → ¬ Arrives n H u k) :
    2*occupied (fun k => decide (Arrives n H u k)) m ≤ m-b+1 := by
  let f := fun k => decide (Arrives n H u k)
  have zero (j : Nat) (le : j ≤ b) : occupied f j = 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have e : f j = false := decide_eq_false (empty _ (by omega))
      rw [occupied,e,ih (by omega)]
      rfl
  have cap (d : Nat) (le : b+d ≤ m) : 2*occupied f (b+d) ≤ d+1 := by
    induction d using Nat.strongRecOn with
    | ind d ih =>
      match d with
      | 0 => rw [zero _ (by omega)]; decide
      | 1 =>
        rw [occupied,zero _ (by omega)]
        cases f b <;> decide
      | d+2 =>
        have prev := ih d (by omega) (by omega)
        have dis : f (b+d) = true → f (b+d+1) = false := by
          intro hit
          apply decide_eq_false
          intro both
          have eq := meeting_parity long (by omega : b+d < n) (by omega : b+d+1 < n)
            (of_decide_eq_true hit) both
          omega
        rw [show b+(d+2)=b+d+1+1 by omega,occupied,occupied]
        cases e : f (b+d) with
        | false => cases f (b+d+1) <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
        | true => rw [dis e]; simp only [Bool.toNat_true,Bool.toNat_false]; omega
  have ans := cap (m-b) (by omega)
  rw [Nat.add_sub_of_le bound] at ans
  exact ans

theorem load_cap {n H u b : Nat} (long : 10 ≤ H) (bound : b ≤ n)
    (empty : ∀ k, k < b → ¬ Arrives n H u k) :
    2*loadAt n H u ≤ n-b+1 :=
  load_prefix_cap long bound (Nat.le_refl _) empty

/-- A common deadline for the first b widths gives a bound on the
number of origins for every endpoint, with no enumeration of endpoints. -/
theorem cap_of_deadline {b D : Nat} (cert : ∀ k, k < b → cleared k D)
    (n H u : Nat) (long : 10 ≤ H) (seen : b+2 ≤ H ∨ 2*b ≤ n+42+H) (enough : D ≤ H ∨ D+b ≤ n+43+H) :
    2*loadAt n H u ≤ n-b+1 := by
  have clear (k : Nat) (hk : k < min b n) : ¬Arrives n H u k := by
    rintro ⟨x,lt,big,a,bit,l,p,d,s,_⟩
    have test := (eligible_iff (by omega) lt (Nat.le_refl k) p d).mpr
      ⟨survivesTo_mono (by omega) s,Or.inr (survivesTo_mono (by omega) s)⟩
    exact cert k (by omega) x lt
      ⟨big,lt,a,bit,l,by omega,p,d,test⟩ (survivesTo_mono (by omega) s)
  have := load_cap long (by omega : min b n ≤ n) clear
  omega

theorem prefix_cap (n H u : Nat) (long : 10 ≤ H)
    (enough : 141 ≤ H ∨ 222 ≤ n+H) :
    2*loadAt n H u ≤ n-124+1 :=
  cap_of_deadline (b := 124) (D := 141) (fun k h => Cut124.first_124 k (by omega))
    n H u long (by omega) (by omega)

theorem finite_cap (n H u : Nat) (hi : n ≤ 370) (long : 10 ≤ H)
    (enough : 141 ≤ H ∨ 222 ≤ n+H) : 3*loadAt n H u ≤ n := by
  have := prefix_cap n H u long enough
  omega

#print axioms meeting_parity
#print axioms load_cap
#print axioms cap_of_deadline
#print axioms finite_cap
end MassFrontier
