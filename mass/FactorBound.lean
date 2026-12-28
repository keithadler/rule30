import FactorReturns
open GapBalance
namespace FactorGrowth
set_option maxHeartbeats 3000000
variable {f : Nat → Nat} {R N K D : Nat}

theorem abundance (lim : Limited f K) (room : 2*N+2*D+K≤R)
    (large : 9*D+8*K+8≤N) : Rich f R N (N+D+1) := by
  apply Classical.byContradiction
  intro lack
  let a := 4*D+4*K+4
  have step (n : Nat) (h : n<N) : ∃ i, Split f R i n := by
    obtain ⟨i,_,_,s⟩ := locate lim (by omega) (down (n:=n) lim room lack (by omega)) (Nat.le_refl n)
    exact ⟨i,s⟩
  have many (n : Nat) (h : n≤N) : Rich f R n (n+1+min D (n-a)) := by
    induction n with
    | zero =>
      refine ⟨fun _ => 0,fun _ _ => Nat.zero_le _,?_⟩
      intro i j lt hj;omega
    | succ n ih =>
      have prev := ih (by omega)
      by_cases e : a≤n ∧ n<a+D
      · apply restrict (grow_two prev (two lim room lack (by unfold a at *;omega) (by unfold a at *;omega)))
        omega
      obtain ⟨i,s⟩ := step n h
      apply restrict (grow prev s);omega
  exact lack (restrict (many N (by omega)) (by unfold a;omega))

/-- At least 1.1 N distinct factors among the first 2.3 N + 1 starts. -/
theorem tenth (lim : Limited f K) (large : 80*(K+1)≤N) :
    Rich f (23*N/10) N (N+N/10+1) :=
  abundance lim (by omega) (by omega)

open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier MixedClock

def stream (y t i : Nat) := (readBit y (t+i)).toNat

theorem limited {y : Nat} (nz : y≠0) (t : Nat) : Limited (stream y t) (y.log2+t) := by
  intro i j n lt e
  obtain ⟨a,l,h⟩ := distinguish nz (show t+i<t+j by omega)
  apply Nat.le_of_not_gt
  intro big
  have eq := e a (by omega)
  unfold stream at eq
  rw [← Nat.add_assoc,← Nat.add_assoc t] at eq
  exact h (by cases x : readBit y (t+i+a) <;> cases z : readBit y (t+j+a) <;> simp_all)

theorem trace_bound {y N t : Nat} (nz : y≠0) (large : 80*(y.log2+t+1)≤N) :
    Rich (stream y t) (23*N/10) N (N+N/10+1) := tenth (limited nz t) large

#print axioms abundance
#print axioms trace_bound
end FactorGrowth
