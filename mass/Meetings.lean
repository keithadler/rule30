import Pressure
open Ruliology.CellularAutomata
open Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge Adjacent
namespace MassFrontier

/-- The added bit is mandatory. A common row u is tested when the
highest set bit reaches n+42. H counts observations beyond that point. -/
def Arrives (n H u k : Nat) : Prop :=
  ∃ x, x < 2^k ∧ 16 ≤ k ∧ x.testBit (k-1) = true ∧ x.testBit (k-2) = false ∧
    x % 65536 = 33110 ∧ SurvivesTo x k ∧ ¬SurvivesTo x (k+1) ∧
    SurvivesTo (x+2^k) (n+42-k+H) ∧ iter F (n+42-k) (x+2^k) = u

instance (n H u k : Nat) : Decidable (Arrives n H u k) := by
  unfold Arrives; infer_instance

def loadAt (n H u : Nat) := occupied (fun k => decide (Arrives n H u k)) n

theorem joint_pressure {y : Nat} (perm : Immortal y) (r n H : Nat)
    (large : 2^r * (y.log2+1939) ≤ n+17) :
    let u := iter F (n+42-y.log2) y
    u < 2^(n+43) ∧ n+r ≤ 3*loadAt n H u + y.log2+1926 := by
  let u := iter F (n+42-y.log2) y
  have size := Nat.le_trans (Nat.le_mul_of_pos_left (y.log2+1939)
    (Nat.pow_pos (by decide : 0 < 2))) large
  constructor
  · have top := (Rule30PeriodTwoWidth13.iter_top y (nonzero perm) (n+42-y.log2)).1
    rwa [show y.log2+(n+42-y.log2)+1=n+43 by omega] at top
  let f := fun k => decide (Arrives n H u k)
  let g := fun k => if k<n then f k else true
  have mark : Marks y g := by
    intro k big par tick
    unfold g
    split
    · rename_i lt
      obtain ⟨x,⟨lo,small,a,b,code,_,prev,dead,_⟩,s,meet⟩ := meeting_at_read perm k big par tick
      exact decide_eq_true (show Arrives n H u k from
        ⟨x,small,lo,a,b,code,prev,dead,s _,meet _ (by omega)⟩)
    · rfl
  have eq (j : Nat) (le : j ≤ n) : occupied g j = occupied f j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [occupied,occupied,ih (by omega),show g j = f j by simp [g,show j<n by omega]]
  have z := pressure perm r n large g mark
  rw [eq _ (by omega)] at z
  exact z

/-- Each endpoint may keep a different set of widths. -/
def SparseMeetings := ∃ C : Nat, ∀ N, ∃ n H, N ≤ n ∧
  ∀ u, u < 2^(n+43) → 3*loadAt n H u ≤ n+C

theorem sparse_meetings_iff : SparseMeetings ↔ MassDiverges := by
  constructor
  · rintro ⟨C,windows⟩
    apply finite_seeds_terminate_iff_mass_diverges.mp
    intro y
    apply Classical.byContradiction
    intro no
    have perm : Immortal y := fun h => Classical.byContradiction (fun bad => no ⟨h,bad⟩)
    let r := C+y.log2+1927
    obtain ⟨n,H,big,ok⟩ := windows (2^r * (y.log2+1939))
    obtain ⟨lt,lower⟩ := joint_pressure perm r n H (by omega)
    have upper := ok _ lt
    unfold r at lower; omega
  · intro md
    refine ⟨0,fun n => ?_⟩
    obtain ⟨H,clear⟩ := md (n+1)
    refine ⟨n,H,by omega,fun u _ => ?_⟩
    have z (k : Nat) (lt : k < n) : ¬Arrives n H u k := by
      rintro ⟨x,small,_,_,_,_,_,_,s,_⟩
      have hi := (add_two_pow_mod_and_bits small).1
      have bound (a : Nat) : popcount ((x+2^k) % 2^a) ≤ a := by
        induction a with
        | zero => simp [Nat.mod_one,popcount_zero]
        | succ a ih => rw [popcount_mod_pow2_succ]; split <;> omega
      have wt := bound (k+1)
      rw [Nat.mod_eq_of_lt hi] at wt
      exact clear _ (by omega) (survivesTo_mono (by omega) s)
    have empty (j : Nat) (le : j ≤ n) :
        occupied (fun k => decide (Arrives n H u k)) j = 0 := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [occupied,ih (by omega),decide_eq_false (z j (by omega))]
        rfl
    unfold loadAt
    rw [empty _ (by omega)]
    omega
#print axioms joint_pressure
#print axioms sparse_meetings_iff
end MassFrontier
