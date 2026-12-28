import FiniteTransfer
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Adjacent
namespace FiniteTransfer

def start (n : Nat) := (n+49)/2
def Gap (n H u p k : Nat) := Predicted n u p k ∧ ¬ Arrives n H u k
def Clear (n H : Nat) := ∀ u, u < 2^(n+43) → (∃ j, j<n ∧ Arrives n H u j) →
    ∀ p, p<2 → ∃ k, Gap n H u p k

theorem near {n H u j p : Nat} (large : 56 ≤ n) (long : n ≤ H)
    (lt : j<n) (a : Arrives n H u j) (hp : p<2) :
    ∃ k, Predicted n u p k ∧ k ≤ start n+3 := by
  obtain ⟨x,_,_,_,_,_,_,_,s,atU⟩ := a
  let k := start n + (if start n % 2 = p then 0 else 1)
  have b : n+48 ≤ 2*k ∧ k ≤ start n+1 ∧ k%2=p ∧ k+2<n := by
    unfold k start; split <;> omega
  let i := 2*k-n-48
  cases e : readBit u i with
  | true => exact ⟨k,⟨b.1,by omega,b.2.2.1,e⟩,by omega⟩
  | false =>
    let v := x+2^j
    let m := n+42-j+i
    have z : readBit v m = false := by
      unfold readBit m v
      rw [iter_F_add,atU]; exact e
    have ok : SurvivesTo v (m+5) := survivesTo_mono (by unfold m i; omega) s
    have even : m%2=0 := by
      by_cases c : m%2=0
      · exact c
      have h := odd_read (y := v) (h := m) (by omega) (survivesTo_mono (by omega) ok)
      rw [z] at h
      contradiction
    have live := survivesTo_shift_at_even_zero v (m/2) 5
      (by rw [show 2*(m/2)=m by omega]; exact ok)
    rw [show 2*(m/2)=m by omega] at live
    have law : ∀ a b c d e : Bool, accept [a,b,c,d,e] = true → e = true := by decide +kernel
    let w := iter F m v
    have tick : readBit v (m+4) = true := by
      unfold readBit; rw [iter_F_add]
      exact law (readBit w 0) (readBit w 1) (readBit w 2) (readBit w 3) (readBit w 4) (live z).1
    refine ⟨k+2,⟨by omega,by omega,by omega,?_⟩,by omega⟩
    unfold readBit
    rw [← atU,← iter_F_add,show n+42-j+(2*(k+2)-n-48)=m+4 by unfold m i; omega]
    exact tick

/-- The search for any hole reduces to a fixed window, independent of n and H. -/
theorem localize {n H u j p : Nat} (large : 56 ≤ n) (long : n ≤ H)
    (lt : j<n) (a : Arrives n H u j) (hp : p<2) :
    (∃ k, Gap n H u p k) ↔ ∃ k, Gap n H u p k ∧ k ≤ start n+1889 := by
  refine ⟨?_,fun ⟨k,g,_⟩ => ⟨k,g⟩⟩
  rintro ⟨k,pr,no⟩
  obtain ⟨l,pl,b⟩ := near large long lt a hp
  by_cases c : Arrives n H u l
  · have far : ¬ l+1887 ≤ k := by
      intro h
      exact no (transfer long c h (by rw [pl.2.2.1]; exact pr))
    exact ⟨k,⟨pr,no⟩,by omega⟩
  · exact ⟨l,⟨pl,c⟩,by omega⟩

theorem other_parity {n H u j p : Nat} (large : 56 ≤ n) (long : n ≤ H)
    (lt : j<n) (a : Arrives n H u j) (hp : p<2) (diff : j%2 ≠ p) :
    ∃ k, Gap n H u p k ∧ k ≤ start n+3 := by
  obtain ⟨k,pr,b⟩ := near large long lt a hp
  exact ⟨k,⟨pr,fun r => diff ((meeting_parity (by omega) lt pr.2.1 a r).trans pr.2.2.1)⟩,b⟩

theorem no_early {n H u j : Nat} (long : n ≤ H) (clear : Clear n H)
    (size : u < 2^(n+43)) (lt : j<n) (a : Arrives n H u j) :
    start n < j+1887 := by
  obtain ⟨k,p,no⟩ := clear u size ⟨j,lt,a⟩ (j%2) (by omega)
  have lo := p.1
  apply Nat.lt_of_not_ge
  intro h
  exact no (transfer long a (by unfold start at h; omega) p)

theorem finite_clear (n H : Nat) (large : 56 ≤ n) (hi : n ≤ 192)
    (long : n ≤ H) (extra : 141 ≤ H) : Clear n H := by
  rintro u _ ⟨j,lt,a⟩ p hp
  obtain ⟨k,pr,b⟩ := near large long lt a hp
  have small : k ≤ 123 := by unfold start at b; omega
  refine ⟨k,pr,?_⟩
  rintro ⟨x,bound,big,l,r,c,prev,d,s,_⟩
  have test := (eligible_iff (by omega) bound (Nat.le_refl k) prev d).mpr
    ⟨survivesTo_mono (by omega) s,Or.inr (survivesTo_mono (by omega) s)⟩
  exact Cut124.first_124 k small x bound
    ⟨big,bound,l,r,c,by omega,prev,d,test⟩ (survivesTo_mono (by omega) s)

#print axioms near
#print axioms localize
#print axioms other_parity
#print axioms no_early
#print axioms finite_clear
end FiniteTransfer
