import FinitePressure
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Adjacent MassFrontier FiniteTransfer FinitePressure
namespace SplitScale

theorem blocked {k D n H u : Nat} (ban : cleared k D)
    (lt : k<n) (long : n ≤ H) (time : D ≤ H) : ¬ Arrives n H u k := by
  rintro ⟨x,small,big,a,b,c,prev,dead,s,_⟩
  have test := (eligible_iff (by omega) small (Nat.le_refl _) prev dead).mpr
    ⟨survivesTo_mono (by omega) s,Or.inr (survivesTo_mono (by omega) s)⟩
  exact ban x small ⟨big,small,a,b,c,by omega,prev,dead,test⟩
    (survivesTo_mono (by omega) s)

/-- A certified hole imposes a reset on every sufficiently narrow source
of the matching parity, even when the source itself is not a repair. -/
theorem forced_reset {k D y : Nat} (ban : cleared k D) (nz : y ≠ 0)
    (far : y.log2+1887 ≤ k) (par : k%2=y.log2%2)
    (s : SurvivesTo y (k+43-y.log2+max (k+1) D)) :
    readBit y (2*k-y.log2-6) = false := by
  cases h : readBit y (2*k-y.log2-6) with
  | false => rfl
  | true =>
    have hit := transfer_seed (n := k+1) (H := max (k+1) D) (by omega)
      nz rfl s rfl far (by omega) par h
    exact False.elim (blocked ban (by omega) (by omega) (by omega) hit)

def deadline (k D : Nat) := k+43+max (k+1) D

theorem odd_kill {k D y : Nat} (ban : cleared k D) (odd : k%2=1)
    (nz : y ≠ 0) (far : y.log2+1887 ≤ k) (par : y.log2%2=1) :
    ¬ SurvivesTo y (deadline k D) := by
  intro s
  unfold deadline at s
  have z := forced_reset ban nz far (by omega) (survivesTo_mono (by omega) s)
  have t := odd_read (y := y) (h := 2*k-y.log2-6) (by omega)
    (survivesTo_mono (by omega) s)
  rw [z] at t
  contradiction

theorem pair_kill {k l D E y : Nat} (a : cleared k D) (b : cleared l E)
    (step : l=k+2 ∨ l=k+4) (nz : y ≠ 0) (far : y.log2+1887 ≤ k)
    (par : y.log2%2=k%2) :
    ¬ SurvivesTo y (max (deadline k D) (deadline l E)) := by
  intro s
  unfold deadline at s
  have z := forced_reset a nz far par.symm (survivesTo_mono (by omega) s)
  have w := forced_reset b nz (by omega) (by omega) (survivesTo_mono (by omega) s)
  let t := 2*k-y.log2-6
  have even : t%2=0 := by
    by_cases e : t%2=0
    · exact e
    have c := odd_read (y := y) (h := t) (by omega) (survivesTo_mono (by unfold t; omega) s)
    exact False.elim (by rw [show readBit y t = false from z] at c; contradiction)
  have ok := survivesTo_shift_at_even_zero y (t/2) 9
    (survivesTo_mono (by unfold t; omega) s)
  rw [show 2*(t/2)=t by omega] at ok
  have law : ∀ a b c d e f g h i : Bool,
      accept [a,b,c,d,e,f,g,h,i] = true → e = true ∧ i = true := by decide +kernel
  let v := iter F t y
  have h : readBit y (t+4) = true ∧ readBit y (t+8) = true := by
    unfold readBit
    rw [iter_F_add,iter_F_add]
    exact law (readBit v 0) (readBit v 1) (readBit v 2) (readBit v 3) (readBit v 4)
      (readBit v 5) (readBit v 6) (readBit v 7) (readBit v 8) (ok z).1
  rcases step with rfl|rfl
  · rw [show 2*(k+2)-y.log2-6=t+4 by unfold t; omega,h.1] at w
    contradiction
  · rw [show 2*(k+4)-y.log2-6=t+8 by unfold t; omega,h.2] at w
    contradiction

#print axioms forced_reset
#print axioms odd_kill
#print axioms pair_kill
end SplitScale

namespace SplitScale

/-- The odd and even checks need not have overlapping width ranges or deadlines. -/
structure Checks (N n : Nat) where
  o : Nat
  k : Nat
  l : Nat
  D : Nat
  E : Nat
  G : Nat
  odd : o%2=1
  even : k%2=0
  step : l=k+2 ∨ l=k+4
  oddScale : N+1887 ≤ o
  evenScale : 7*n+267+30*1886 ≤ 30*k
  oddBan : cleared o D
  leftBan : cleared k E
  rightBan : cleared l G

def horizon {N n : Nat} (c : Checks N n) :=
  max n (max (deadline c.o c.D) (max (deadline c.k c.E) (deadline c.l c.G)))

theorem pass {N n H : Nat} (c : Checks N n) (large : 52 ≤ n) (enough : N<n)
    (long : horizon c ≤ H) (u j : Nat) (lt : j<n) (arr : Arrives n H u j) :
    (j%2=0 → 3*loadAt n H u ≤ n) ∧ (j%2=1 → 2*loadAt n H u + N ≤ n) := by
  unfold horizon at long
  constructor
  · intro even
    apply Nat.le_of_not_gt
    intro excess
    obtain ⟨i,small,a⟩ := early_excess large (by omega : n ≤ H) ⟨j,lt,arr,even⟩ excess
    have par := meeting_parity (by omega) (by omega : i<n) lt a arr
    obtain ⟨y,nz,size,s,_⟩ := source_exists a
    have scale := c.evenScale
    exact pair_kill c.leftBan c.rightBan c.step nz (by omega) (by rw [size,par,even,c.even])
      (survivesTo_mono (by omega) s)
  · intro odd
    have clear (i : Nat) (lo : i<N+1) : ¬ Arrives n H u i := by
      intro a
      have par := meeting_parity (by omega) (by omega : i<n) lt a arr
      obtain ⟨y,nz,size,s,_⟩ := source_exists a
      have scale := c.oddScale
      exact odd_kill c.oddBan c.odd nz (by omega) (by omega)
        (survivesTo_mono (by omega) s)
    have cap := load_cap (by omega : 10 ≤ H) (by omega : N+1 ≤ n) clear
    omega

theorem light {N n H : Nat} (c : Checks N n) (large : 52 ≤ n) (enough : N<n)
    (long : horizon c ≤ H) : Light n H N 0 := by
  intro j u a
  exact pass c large enough long u j a.1.1 a.1.2.2

def OddHoles := ∀ b, ∃ o D, b ≤ o ∧ o%2=1 ∧ cleared o D
def EvenHoles := ∀ b, ∃ k l E G, b ≤ k ∧ k%2=0 ∧ (l=k+2 ∨ l=k+4) ∧
  cleared k E ∧ cleared l G

theorem combine (odd : OddHoles) (even : EvenHoles) : LightFirst := by
  intro N
  let n := max 52 (N+1)
  obtain ⟨o,D,lo,p,a⟩ := odd (N+1887)
  obtain ⟨k,l,E,G,lb,q,step,b,c⟩ := even ((7*n+296)/30+1886)
  let checks : Checks N n := ⟨o,k,l,D,E,G,p,q,step,lo,by omega,a,b,c⟩
  refine ⟨n,horizon checks,0,by simp [n]; omega,by unfold horizon; omega,?_⟩
  exact light checks (by unfold n; omega) (by unfold n; omega) (Nat.le_refl _)

theorem split_iff : LightFirst ↔ OddHoles ∧ EvenHoles := by
  refine ⟨?_,fun h => combine h.1 h.2⟩
  intro good
  have md := light_first_iff.mp good
  have all (k : Nat) : ∃ D, cleared k D := by
    apply (cleared_iff _).mpr
    rintro ⟨x,_,s⟩
    obtain ⟨H,d⟩ := finite_seeds_terminate_iff_mass_diverges.mpr md (x+2^k)
    exact d (s H)
  constructor
  · intro b
    obtain ⟨D,a⟩ := all (2*b+1)
    exact ⟨_,D,by omega,by omega,a⟩
  · intro b
    obtain ⟨E,a⟩ := all (2*b)
    obtain ⟨G,c⟩ := all (2*b+4)
    exact ⟨_,_,E,G,by omega,by omega,by omega,a,c⟩
#print axioms pass
#print axioms light
#print axioms combine
#print axioms split_iff
end SplitScale

namespace SplitScale
/-- Unconditional passing tables, using the private Cut124 certificate. -/
theorem odd125 {n H : Nat} (lo : 200 ≤ n) (odd : n%2=1)
    (long : n ≤ H) (j u : Nat) (lt : j<n) (a : Arrives n H u j)
    (p : j%2=1) : 2*loadAt n H u + 125 ≤ n := by
  have off (i : Nat) (l : i<n) (e : i%2=0) : ¬ Arrives n H u i := by
    intro arr
    have := meeting_parity (by omega) lt l a arr
    omega
  have clear (i : Nat) (low : i<125) : ¬ Arrives n H u i := by
    by_cases e : i=124
    · exact off _ (by omega) (by omega)
    exact blocked (Cut124.first_124 _ (by omega : i ≤ 123)) (by omega) long (by omega)
  have cap := load_prefix_cap (m := n-1) (by omega : 10 ≤ H)
    (by omega : 125 ≤ n-1) (by omega) clear
  have last := decide_eq_false (off (n-1) (by omega) (by omega))
  unfold loadAt
  conv => lhs; lhs; rhs; arg 2; rw [show n=n-1+1 by omega]
  rw [occupied,last,Bool.toNat_false]
  omega

theorem finite_pass {n H : Nat} (lo : 200 ≤ n) (hi : n ≤ 496) (odd : n%2=1)
    (long : n ≤ H) (j u : Nat) (lt : j<n) (a : Arrives n H u j) :
    (j%2=0 → 3*loadAt n H u ≤ n) ∧ (j%2=1 → 2*loadAt n H u + 125 ≤ n) := by
  refine ⟨fun e => even_through_496 lo hi long ⟨j,lt,a,e⟩,?_⟩
  exact odd125 lo odd long j u lt a

theorem scales125 (N : Nat) (le : N ≤ 125) :
    ∃ n H d : Nat, 2^d*(N+1) ≤ n ∧ n ≤ H ∧ Light n H N d := by
  refine ⟨495,495,0,by simp; omega,by omega,?_⟩
  intro j u first
  obtain ⟨a,b⟩ := finite_pass (by decide) (by decide) (by decide) (by decide)
    j u first.1.1 first.1.2.2
  exact ⟨a,fun h => by have := b h; omega⟩
#print axioms finite_pass
#print axioms scales125
end SplitScale
