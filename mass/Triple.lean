import Deadlines
open Ruliology.CellularAutomata
open Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge Adjacent
namespace MassFrontier

/-- Three distinct histories with identical first 16 observations. -/
def tailWord (d : Nat) : Fin 3 → List Bool
  | 0 => block10 ++ (block6 ++ (if d = 38 then block6 else block10))
  | 1 => block6 ++ (block10 ++ (if d = 38 then block6 else block10))
  | 2 => if d = 38 then block6 ++ (block6 ++ block10)
         else block10 ++ (block10 ++ block6)

theorem routes {d : Nat} (h : d=38 ∨ d=42) (i : Fin 3) :
    Blocks (tailWord d i) ∧ (past (tailWord d i)).length = d := by
  obtain ⟨i,lt⟩ := i
  have e : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases h with rfl|rfl <;> rcases e with rfl|rfl|rfl <;>
    first
    | exact ⟨.ten (.six (.six .empty)),rfl⟩
    | exact ⟨.six (.ten (.six .empty)),rfl⟩
    | exact ⟨.six (.six (.ten .empty)),rfl⟩
    | exact ⟨.ten (.six (.ten .empty)),rfl⟩
    | exact ⟨.six (.ten (.ten .empty)),rfl⟩
    | exact ⟨.ten (.ten (.six .empty)),rfl⟩

theorem different {d : Nat} (h : d=38 ∨ d=42) :
    ∀ i j, past (tailWord d i) = past (tailWord d j) → i=j := by
  rcases h with rfl|rfl <;> decide +kernel

def TripleAt (k : Nat) : Prop :=
  ∃ d z, (d=38 ∨ d=42) ∧ ∀ i : Fin 3, ∃ x,
    SwitchParent x k k ∧ Immortal (x+2^k) ∧
    trace (x+2^k) d = past (tailWord d i) ∧ iter F d (x+2^k) = z

private theorem triple_at {y t : Nat} (nz : y ≠ 0) (late : 1921 ≤ t)
    (life : Immortal (iter F t y)) (d : Nat) (h : d=38 ∨ d=42)
    (one : readBit (iter F t y) (y.log2+t-2*d-6) = true) :
    TripleAt (y.log2+t-d) := by
  refine ⟨d,iter F t y,h,?_⟩
  intro i
  obtain ⟨steps,len⟩ := routes h i
  obtain ⟨u,c,eq,tr⟩ := prepend nz late life _ steps _ len (by omega)
  have bit : readBit u (y.log2+t-d-6) = true := by
    unfold readBit
    rw [show y.log2+t-d-6 = d+(y.log2+t-2*d-6) by omega,iter_F_add,eq]
    exact one
  obtain ⟨x,p,perm,rfl⟩ := parent_of_bit (by omega) c bit
  exact ⟨x,p,perm,tr,eq⟩

private theorem no_eight {z : Nat} (live : Immortal z) (j : Nat)
    (zero : readBit z j = false) : readBit z (j+8) = true := by
  have even : j%2 = 0 := by
    by_cases a : j%2 = 0
    · exact a
    have e := odd_read (h := j) (by omega) (live _)
    rw [zero] at e
    contradiction
  have good : SurvivesTo (iter F j z) 9 := by
    have e := survivesTo_shift_at_even_zero z (j/2) 9 (live _)
    rw [show 2*(j/2)=j by omega] at e
    exact (e zero).1
  have law : ∀ a b c d e f g h i : Bool,
      accept [a,b,c,d,e,f,g,h,i] = true → i = true := by decide +kernel
  unfold readBit
  rw [iter_F_add]
  let u := iter F j z
  exact law (readBit u 0) (readBit u 1) (readBit u 2) (readBit u 3)
    (readBit u 4) (readBit u 5) (readBit u 6) (readBit u 7) (readBit u 8) good

theorem dense_triples {y : Nat} (perm : Immortal y) (L : Nat)
    (big : y.log2+1921 ≤ L) : ∃ k, L ≤ k ∧ k < L+14 ∧ TripleAt k := by
  let r := (L+43-y.log2)/2
  obtain ⟨a,ha,reset,_⟩ := survivesTo_exists_reset_in_five_even_steps y r 1
    (by decide) (perm _)
  let t := 2*(r+a)
  have life : Immortal (iter F t y) :=
    fun h => (survivesTo_shift_at_even_zero y (r+a) h (perm _) reset).1
  have span : L+42 ≤ y.log2+t ∧ y.log2+t ≤ L+51 := by unfold t r; omega
  cases bit : readBit (iter F t y) (y.log2+t-2*42-6) with
  | true => exact ⟨y.log2+t-42,by omega,by omega,
      triple_at (nonzero perm) (by omega) life 42 (.inr rfl) bit⟩
  | false =>
    refine ⟨y.log2+t-38,by omega,by omega,
      triple_at (nonzero perm) (by omega) life 38 (.inl rfl) ?_⟩
    rw [show y.log2+t-2*38-6=y.log2+t-2*42-6+8 by omega]
    exact no_eight life _ bit

theorem low38 {k : Nat} (big : 38 ≤ k) (triple : TripleAt k) :
    ∃ x, SwitchParent x k k ∧ x % 2^38 = 206638645590 ∧ Immortal (x+2^k) := by
  obtain ⟨d,_,h,all⟩ := triple
  obtain ⟨x,p,s,tr,_⟩ := all 0
  refine ⟨x,p,?_,s⟩
  have e := trace_take (x+2^k) 38 d (by omega)
  rw [tr] at e
  have w : trace (x+2^k) 38 = trace 206638645590 38 := by
    rw [← e]
    rcases h with rfl|rfl <;> decide +kernel
  have code := (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mp w
  rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 big),
      (add_two_pow_mod_and_bits p.2.1).2.1] at code
  exact code

theorem low38_iff_mass :
    (∀ N, ∃ L, N ≤ L ∧ ∀ k, L ≤ k → k < L+14 →
      ∀ x, SwitchParent x k k → x % 2^38 = 206638645590 →
        ∃ H, ¬ SurvivesTo (x+2^k) H) ↔ MassDiverges := by
  rw [← finite_seeds_terminate_iff_mass_diverges]
  constructor
  · intro gaps y
    apply Classical.byContradiction
    intro no
    have perm : Immortal y := fun h => Classical.byContradiction (fun bad => no ⟨h,bad⟩)
    obtain ⟨L,le,clear⟩ := gaps (y.log2+1921)
    obtain ⟨k,lo,hi,triple⟩ := dense_triples perm L le
    obtain ⟨x,p,c,live⟩ := low38 (by omega) triple
    obtain ⟨H,dead⟩ := clear k lo hi x p c
    exact dead (live H)
  · exact fun term N => ⟨N,by omega,fun k _ _ x _ _ => term (x+2^k)⟩

#print axioms dense_triples
#print axioms low38_iff_mass
end MassFrontier
