import SampleCap
import SplitScale
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier FiniteTransfer FinitePressure
namespace SampleCap

def Test (n H N d : Nat) := ∀ j u, First n H j u →
    (j%2=0 → ∃ y, Source n H j u y ∧ 3*count n H u y ≤ n+d) ∧
    (j%2=1 → 2*loadAt n H u + N ≤ n)

def Unbounded := ∀ N, ∃ n H d : Nat, 2^d*(N+1) ≤ n ∧ n ≤ H ∧ Test n H N d

theorem relax {n H N d : Nat} (t : Light n H N d) : Test n H N d := by
  intro j u a
  obtain ⟨y,s⟩ := source_exists a.1.2.2
  obtain ⟨even,odd⟩ := t j u a
  exact ⟨fun h => ⟨y,s,Nat.le_trans (Nat.mul_le_mul_left 3 (subset n H u y)) (even h)⟩,odd⟩

/-- A finite test clears the complete smaller table, including widths
whose six-back readings disagree with the chosen source. -/
theorem shrink {n H B d : Nat} (scale : 2^d*(FinitePressure.threshold B+1) ≤ n)
    (long : n ≤ H) (test : Test n H (FinitePressure.threshold B) d) :
    ∀ j v, j<B → ¬Arrives B (n-B+H) v j := by
  intro l v lt arr
  have le := Nat.le_trans (Nat.le_mul_of_pos_left (FinitePressure.threshold B+1)
    (Nat.pow_pos (by decide : 0 < 2))) scale
  unfold FinitePressure.threshold at le
  obtain ⟨a,sz⟩ := move (by omega : B≤n) lt arr
  obtain ⟨j,u,f⟩ := first_exists (n := n) (H := H) ⟨l,_,by omega,sz,a⟩
  have small := f.2.1 l _ ⟨by omega,sz,a⟩
  obtain ⟨even,odd⟩ := test j u f
  by_cases par : j%2=1
  · have := odd_saturation long f.1.2.2 par
    specialize odd par
    unfold FinitePressure.threshold at odd
    omega
  obtain ⟨y,src,cap⟩ := even (by omega)
  have room : 2^(d+(B+1927))*(j+1939) ≤ n+17 := by
    rw [Nat.pow_add,Nat.mul_assoc]
    have aux := Nat.mul_le_mul_left (2^(B+1927)) (show j+1939 ≤ B+1939 by omega)
    apply Nat.le_trans _ (Nat.le_trans scale (Nat.le_add_right n 17))
    apply Nat.mul_le_mul_left
    unfold FinitePressure.threshold
    exact Nat.le_trans aux (Nat.le_trans (Nat.le_add_right _ B) (Nat.le_trans (Nat.le_add_right _ 1889) (Nat.le_add_right _ 1)))
  have := lower long src _ room
  omega

theorem unbounded_iff : Unbounded ↔ LightFirst := by
  constructor
  · intro tests N
    obtain ⟨n,H,d,scale,long,test⟩ := tests (FinitePressure.threshold (N+1))
    have le := Nat.le_trans (Nat.le_mul_of_pos_left (FinitePressure.threshold (N+1)+1)
      (Nat.pow_pos (by decide : 0 < 2))) scale
    unfold FinitePressure.threshold at le
    refine ⟨N+1,n-(N+1)+H,0,by simp,by omega,?_⟩
    intro j v a
    exact False.elim (shrink scale long test j v a.1.1 a.1.2.2)
  · intro tests N
    obtain ⟨n,H,d,scale,long,t⟩ := tests N
    exact ⟨n,H,d,scale,long,relax t⟩

theorem mass_iff : Unbounded ↔ MassDiverges := unbounded_iff.trans light_first_iff

theorem even_test {n H j u y : Nat} (long : n ≤ H) (first : First n H j u)
    (src : Source n H j u y) (even : j%2=0) (big : 10 ≤ j)
    (room : n+18 ≤ 6*j) : 3*count n H u y ≤ n := by
  by_cases near : n<j+8
  · have cap := load_cap (n := n) (H := H) (u := u) (b := j)
      (by have := first.1.1; omega) (Nat.le_of_lt first.1.1) (by
        intro l lt a
        have := first.2.1 l u ⟨Nat.lt_trans lt first.1.1,first.1.2.1,a⟩
        omega)
    have := subset n H u y
    omega
  have := upper long src even (by omega) 0 (by simp; omega)
  omega

#print axioms shrink
#print axioms mass_iff
#print axioms even_test

private theorem first124 {n H j u : Nat} (lo : 200 ≤ n) (long : n ≤ H)
    (first : First n H j u) : 124≤j := by
  apply Nat.le_of_not_gt
  intro bad
  exact SplitScale.blocked (Cut124.first_124 _ (by omega : j≤123))
    first.1.1 long (by omega) first.1.2.2

theorem through_732 {n H j u y : Nat} (lo : 200 ≤ n) (hi : n ≤ 732)
    (long : n ≤ H) (first : First n H j u) (src : Source n H j u y)
    (even : j%2=0) : 3*count n H u y ≤ n := by
  have big := first124 lo long first
  by_cases ok : n+18 ≤ 6*j
  · exact even_test long first src even (by omega) ok
  have := upper long src even (by omega) 2 (by simp; omega)
  omega

theorem finite_test {n H : Nat} (lo : 200 ≤ n) (hi : n ≤ 732) (odd : n%2=1)
    (long : n ≤ H) : Test n H 125 0 := by
  intro j u a
  obtain ⟨y,s⟩ := source_exists a.1.2.2
  exact ⟨fun h => ⟨y,s,through_732 lo hi long a s h⟩,
    SplitScale.odd125 lo odd long j u a.1.1 a.1.2.2⟩

#print axioms through_732
#print axioms finite_test

/-- The saving below two fifths is uniform even when the leader changes. -/
theorem uniform (R : Nat) {n H j u y : Nat} (lo : 200 ≤ n)
    (scale : 2^(R+6)*(R+41) ≤ n) (long : n ≤ H)
    (first : First n H j u) (src : Source n H j u y) (even : j%2=0) :
    5*count n H u y + R ≤ 2*n := by
  have big := first124 lo long first
  by_cases small : j≤R+6
  · have m := Nat.mul_le_mul_left (2^(R+6)) (show j+35 ≤ R+41 by omega)
    have := upper long src even (by omega) (R+6) (by omega)
    omega
  by_cases room : j+8≤n
  · have := upper long src even (by omega) 0 (by simp; omega)
    omega
  have cap := load_cap (n := n) (H := H) (u := u) (b := j)
    (by omega) (Nat.le_of_lt first.1.1) (by
      intro l lt a
      have := first.2.1 l u ⟨Nat.lt_trans lt first.1.1,first.1.2.1,a⟩
      omega)
  have := subset n H u y
  have := first.1.1
  omega

/-- A pair cleared at about one sixth of n suffices for the even test. -/
theorem pair {n H j u y k l D E : Nat} (lo : 200 ≤ n) (long : n ≤ H)
    (first : First n H j u) (src : Source n H j u y) (even : j%2=0)
    (par : k%2=0) (step : l=k+2 ∨ l=k+4)
    (a : cleared k D) (b : cleared l E) (scale : n+18+6*1886 ≤ 6*k)
    (time : max (SplitScale.deadline k D) (SplitScale.deadline l E) ≤ H) :
    3*count n H u y ≤ n := by
  have big := first124 lo long first
  apply even_test long first src even (by omega)
  apply Nat.le_of_not_gt
  intro late
  obtain ⟨nz,size,s,_⟩ := src
  exact SplitScale.pair_kill a b step nz (by omega) (by omega)
    (survivesTo_mono (by omega) s)

#print axioms uniform
#print axioms pair
end SampleCap
