import MeetingCap
open Ruliology.CellularAutomata
open Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge Adjacent
namespace MassFrontier

/-- A genuine arrival needs the six-back bit to be one. In the upper
part of the search range that bit can be read on the common row. -/
theorem arrival_bit {n H u k : Nat} (late : n+48 ≤ 2*k) (lt : k<n)
    (through : k+1 ≤ n+42-k+H) (a : Arrives n H u k) :
    readBit u (2*k-n-48) = true := by
  obtain ⟨x,small,big,_,_,_,_,dead,s,eq⟩ := a
  have miss : ¬readBit (x+2^k) (k-6) = false := fun h =>
    dead ((drop_bit (by omega) small (survivesTo_mono through s)).mpr h)
  rw [← eq]
  unfold readBit at miss ⊢
  rw [← iter_F_add,show n+42-k+(2*k-n-48)=k-6 by omega]
  exact (by decide : ∀ b : Bool, (¬ b = false) → b = true) _ miss

def Predicted (n u p k : Nat) := n+48 ≤ 2*k ∧ k<n ∧ k%2=p ∧
  readBit u (2*k-n-48) = true

/-- The same row must realize the entire set of marked widths, with
exactly one parity. No choice of a different endpoint for each k. -/
theorem exact_endpoint {y : Nat} (perm : Immortal y) (n H : Nat)
    (big : 2*(y.log2+1921) ≤ n) (long : n ≤ H) :
    let u := iter F (n+42-y.log2) y
    u < 2^(n+43) ∧ ∀ k, n+48 ≤ 2*k → k<n →
      (Arrives n H u k ↔ Predicted n u (y.log2%2) k) := by
  let u := iter F (n+42-y.log2) y
  have top := (Rule30PeriodTwoWidth13.iter_top y (nonzero perm) (n+42-y.log2)).1
  rw [show y.log2+(n+42-y.log2)+1=n+43 by omega] at top
  refine ⟨top,fun k late lt => ?_⟩
  have join (j : Nat) (high : y.log2+1921 ≤ j) (par : j%2=y.log2%2)
      (l : j<n) (tick : readBit y (2*j-y.log2-6) = true) : Arrives n H u j := by
    obtain ⟨x,⟨lo,small,a,b,code,_,prev,dead,_⟩,s,meet⟩ := meeting_at_read perm j high par tick
    exact ⟨x,small,lo,a,b,code,prev,dead,s _,meet _ (by omega)⟩
  constructor
  · intro arr
    refine ⟨late,lt,?_,arrival_bit late lt (by omega) arr⟩
    let j := y.log2+1922
    have par : j%2=y.log2%2 := by unfold j; omega
    have high : y.log2+1921 ≤ j ∧ j+2<n := by unfold j; omega
    cases e : readBit y (2*j-y.log2-6) with
    | true =>
      have c := join j high.1 par (by omega) e
      exact (meeting_parity (by omega : 10 ≤ H) lt (by omega : j < n) arr c).trans par
    | false =>
      have a := (after_zero perm e).1
      rw [show 2*j-y.log2-6+4=2*(j+2)-y.log2-6 by omega] at a
      have plus := Nat.le_trans high.1 (Nat.le_add_right j 2)
      have pe : (j+2)%2=y.log2%2 := by omega
      have c := join (j+2) plus pe high.2 a
      have eq := meeting_parity (by omega : 10 ≤ H) lt high.2 arr c
      omega
  · rintro ⟨_,_,par,tick⟩
    have high := Nat.le_of_mul_le_mul_left (Nat.le_trans big (Nat.le_trans (Nat.le_add_right n 48) late)) (by decide : 0 < 2)
    apply join k high par lt
    change readBit (iter F (n+42-y.log2) y) _ = true at tick
    unfold readBit at tick
    rw [← iter_F_add,show n+42-y.log2+(2*k-n-48)=2*k-y.log2-6 by omega] at tick
    exact tick

/-- One missing predicted origin per endpoint and parity is enough.
Empty endpoints require no work. -/
def MissingOrigins := ∀ N, ∃ n H, N ≤ n ∧ n ≤ H ∧
  ∀ u, u < 2^(n+43) → (∃ j, j<n ∧ Arrives n H u j) →
    ∀ p, p<2 → ∃ k, Predicted n u p k ∧ ¬Arrives n H u k

set_option maxRecDepth 10000 in
theorem missing_iff_mass : MissingOrigins ↔ MassDiverges := by
  constructor
  · intro missing
    apply finite_seeds_terminate_iff_mass_diverges.mp
    intro y
    apply Classical.byContradiction
    intro no
    have perm : Immortal y := fun h => Classical.byContradiction (fun bad => no ⟨h,bad⟩)
    obtain ⟨n,H,big,long,all⟩ := missing (2*(y.log2+1921))
    obtain ⟨size,exactly⟩ := exact_endpoint perm n H big long
    let u := iter F (n+42-y.log2) y
    have nonempty : ∃ j, j<n ∧ Arrives n H u j := by
      have aux : ∀ p n : Nat, 2*(p+1921) ≤ n → p+1939 ≤ n+17 := by intros; omega
      have bound := joint_pressure perm 0 n H (by rw [Nat.pow_zero,Nat.one_mul]; exact aux _ _ big)
      have many : n+0 ≤ 3*loadAt n H u + y.log2+1926 := bound.2
      apply Classical.byContradiction
      intro none
      have z (i : Nat) (le : i ≤ n) :
          occupied (fun k => decide (Arrives n H u k)) i = 0 := by
        induction i with
        | zero => rfl
        | succ i ih =>
          have absent : ¬ Arrives n H u i := fun a => none ⟨i,le,a⟩
          rw [occupied,ih (by omega),decide_eq_false absent]
          rfl
      unfold loadAt at many
      rw [z n (by omega)] at many
      omega
    obtain ⟨k,pred,absent⟩ := all u size nonempty (y.log2%2) (by omega)
    exact absent ((exactly k pred.1 pred.2.1).mpr pred)
  · intro md n
    obtain ⟨H,clear⟩ := md (n+1)
    refine ⟨n,n+H,by omega,by omega,?_⟩
    rintro u _ ⟨k,lt,x,small,_,_,_,_,_,_,s,_⟩
    have bound (a : Nat) : popcount ((x+2^k) % 2^a) ≤ a := by
      induction a with
      | zero => simp [Nat.mod_one,popcount_zero]
      | succ a ih => rw [popcount_mod_pow2_succ]; split <;> omega
    have wt := bound (k+1)
    rw [Nat.mod_eq_of_lt (add_two_pow_mod_and_bits small).1] at wt
    exact False.elim (clear _ (by omega) (survivesTo_mono (by omega) s))

theorem missing_iff_windows : MissingOrigins ↔
    ∀ N, ∃ L, N ≤ L ∧ ∀ k, L ≤ k → k < L+4 → ¬ ForcedAt k :=
  missing_iff_mass.trans gap_iff_mass.symm

#print axioms exact_endpoint
#print axioms missing_iff_windows
end MassFrontier
