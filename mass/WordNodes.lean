import GapAlign
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier MixedClock GapBalance FactorGrowth
namespace Weighted
set_option maxHeartbeats 4000000

theorem pigeon {N M : Nat} (f : Nat → Nat) (small : ∀ i, i<N → f i<M)
    (diff : ∀ i j, i<j → j<N → f i≠f j) : N≤M := by
  induction N generalizing M f with
  | zero => omega
  | succ n ih =>
    have h := small n (by omega)
    let g (i : Nat) := if f i=M-1 then f n else f i
    suffices n≤M-1 by omega
    apply ih g
    · intro i l
      have := small i (by omega)
      have := diff i n l (by omega)
      unfold g; split <;> omega
    intro i j l k
    have := diff i j l (by omega)
    have := diff i n (by omega) (by omega)
    have := diff j n k (by omega)
    unfold g;split <;> split <;> omega

variable {y i j n m : Nat} {u : Nat → Nat}

def Node (y : Nat) (u : Nat → Nat) (i n : Nat) :=
  (∃ j, j≤i ∧ Ident y (u (i+1)) (u j) n) ∧
  ∀ j, j≤i → ¬Ident y (u (i+1)) (u j) (n+1)

theorem node (fresh : ∀ j, j≤i → ¬Ident y (u (i+1)) (u j) m) :
    ∃ n, n<m ∧ Node y u i n := by
  induction m with
  | zero => exact False.elim (fresh 0 (Nat.zero_le i) (by intro k hk;omega))
  | succ m ih =>
    by_cases e : ∃ j, j≤i ∧ Ident y (u (i+1)) (u j) m
    · exact ⟨m,by omega,e,fresh⟩
    obtain ⟨n,l,p⟩ := ih (fun j h x => e ⟨j,h,x⟩)
    exact ⟨n,by omega,p⟩

theorem Node.last (p : Node y u i n) {k} (hk : k≤i)
    (same : Ident y (u (i+1)) (u k) n) :
    readBit y (u (i+1)+n)≠readBit y (u k+n) := by
  intro eq
  apply p.2 k hk
  intro j l
  by_cases e : j=n
  · subst j;exact eq
  exact same j (by omega)

theorem separate (lt : i<j) (p : Node y u i n) (q : Node y u j n)
    (same : Ident y (u (i+1)) (u (j+1)) n) : False := by
  obtain ⟨k,hk,x⟩ := p.1
  have a := p.last hk x
  have b := q.last (by omega : i+1≤j) (fun r l => (same r l).symm)
  have c := q.last (by omega : k≤j) (fun r l => (same r l).symm.trans (x r l))
  cases e : readBit y (u (i+1)+n) <;> cases d : readBit y (u (j+1)+n) <;>
    cases g : readBit y (u k+n) <;> simp_all only [ne_eq,not_true_eq_false]
end Weighted
