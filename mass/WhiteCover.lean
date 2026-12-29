import WhiteScore
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
namespace DiagonalLedger
set_option maxHeartbeats 2000000

/-- Append one more seed bit, dropping branches with a white pair. -/
def keep (t x : Nat) (xs : List Nat) :=
  if white (iter F t x) then [] else xs

def whitePrefixes : Nat → Nat → Nat → List Nat
  | 0, _, x => [x]
  | n+1, t, x =>
    keep t x (whitePrefixes n (t+1) x) ++
    keep t (x+2^(9+t)) (whitePrefixes n (t+1) (x+2^(9+t)))

theorem contains {Y n t : Nat}
    (h : ∀ j, t≤j → j<t+n → white (iter F j Y)=false) :
    Y%2^(9+t+n) ∈ whitePrefixes n t (Y%2^(9+t)) := by
  induction n generalizing t with
  | zero => simp [whitePrefixes]
  | succ n ih =>
    have a := ih (t:=t+1) (fun j l r => h j (by omega) (by omega))
    have p := h t (by omega) (by omega)
    rw [whiteLocal] at p
    rw [show 9+(t+1)+n=9+t+(n+1) by omega,show 9+(t+1)=10+t by omega] at a
    have s : Y%2^(10+t)=Y%2^(9+t) ∨ Y%2^(10+t)=Y%2^(9+t)+2^(9+t) := by
      rw [show 10+t=9+t+1 by omega]; exact splitBit Y _
    rw [whitePrefixes,List.mem_append]
    rcases s with b|b
    · rw [b] at a p
      exact .inl (by simp [keep,p,a])
    rw [b] at a p
    exact .inr (by simp [keep,p,a])

theorem upper (n t x : Nat) (small : x<2^(9+t)) :
    500^n*(whitePrefixes n t x).length≤733^n*score (iter F t x%512) := by
  induction n generalizing t x with
  | zero =>
    simpa only [Nat.pow_zero,Nat.one_mul,whitePrefixes,List.length_cons,List.length_nil]
      using (scores ⟨iter F t x%512,by omega⟩).1
  | succ n ih =>
    have one (y : Nat) (b : y<2^(9+t)*2) :
        500^n*(keep t y (whitePrefixes n (t+1) y)).length≤733^n*pay (iter F t y) := by
      unfold keep pay
      split
      · simp
      have a := ih (t+1) y (by rw [show 9+(t+1)=9+t+1 by omega,Nat.pow_succ]; exact b)
      rw [iter_F_add] at a
      exact a
    have both := Nat.add_le_add (one x (by omega)) (one (x+2^(9+t)) (by omega))
    rw [←Nat.mul_add,←Nat.mul_add] at both
    rw [whitePrefixes,List.length_append,Nat.pow_succ',Nat.mul_assoc,Nat.pow_succ]
    refine Nat.le_trans (Nat.mul_le_mul_left 500 both) ?_
    rw [Nat.mul_left_comm,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (twins x t small)

#print axioms contains
#print axioms upper
end DiagonalLedger
