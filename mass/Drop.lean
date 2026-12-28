import Rescue
import EarlyExit
open Ruliology.CellularAutomata
open Rule30ZeroCoastBridge Rule30ZeroBoundary.IntegerForm
namespace MassFrontier

private theorem last_seven :
    ∀ a : Nat, a < 5 → ∀ o b c d e f g v : Bool,
    acceptRest o a [b,c,d,e,f,g,v] = true →
    acceptRest o a [b,c,d,e,f,g,!v] = !b := by decide +kernel

private theorem through_prefix (p : List Bool) (o : Bool) (a : Nat) (ha : a < 5)
    (b c d e f g v : Bool)
    (ok : acceptRest o a (p ++ [b,c,d,e,f,g,v]) = true) :
    acceptRest o a (p ++ [b,c,d,e,f,g,!v]) = !b := by
  induction p generalizing o a with
  | nil => exact last_seven a ha o b c d e f g v ok
  | cons t p ih =>
    obtain ⟨q,hq,hrest⟩ := EarlyExit.next_valid o a t _ ok
    have limit : ∀ n : Nat, n < 5 → ∀ u w : Bool, (nextAge u n w).getD 0 < 5 := by decide
    have bound := limit a ha o t
    rw [hq] at bound
    have recStep := ih (!o) q bound hrest
    rw [List.cons_append, ← acceptFinal_isSome_eq_acceptRest, acceptFinal, hq]
    exact (acceptFinal_isSome_eq_acceptRest _ _ _).trans recStep

theorem last_flip (p : List Bool) (b c d e f g v : Bool)
    (ok : accept (p ++ [b,c,d,e,f,g,v]) = true) :
    accept (p ++ [b,c,d,e,f,g,!v]) = !b := by
  cases p with
  | nil =>
    exact (by decide : ∀ i j k l m n r : Bool, accept [i,j,k,l,m,n,r] = true →
      accept [i,j,k,l,m,n,!r] = !i) b c d e f g v ok
  | cons t p =>
    simp only [List.cons_append,accept,Bool.and_eq_true] at ok
    rw [List.cons_append,accept,ok.1,Bool.true_and]
    exact through_prefix p true 0 (by decide) b c d e f g v ok.2

def readBit (y h : Nat) := (iter F h y).testBit 0

/-- For a seed carrying bit h, removing it preserves the new observation
exactly at a free choice. A zero six places earlier marks that choice. -/
theorem drop_bit {h x : Nat} (hh : 6 ≤ h) (lt : x < 2^h)
    (ok : SurvivesTo (x+2^h) (h+1)) :
    SurvivesTo x (h+1) ↔ readBit (x+2^h) (h-6) = false := by
  let y := x+2^h
  obtain ⟨_,_,eq,flip⟩ := (trace_bit_depends_on_seed_bit h x lt).1
  unfold Rule30PeriodTwoWidth13.tr at flip
  have rev : (iter F h x).testBit 0 = !(iter F h y).testBit 0 := by
    unfold y
    rw [flip,Bool.not_not]
  have shape : trace y h = trace y (h-6) ++ trace (iter F (h-6) y) 6 := by
    rw [← trace_add, Nat.sub_add_cancel hh]
  change SurvivesTo y (h+1) at ok
  unfold SurvivesTo at ok ⊢
  rw [trace_succ_right,shape,List.append_assoc] at ok
  rw [trace_succ_right,← eq,rev]
  change accept (trace y h ++ [!(iter F h y).testBit 0]) = true ↔ _
  rw [shape,List.append_assoc]
  have step := last_flip (trace y (h-6)) (readBit y (h-6))
    (readBit (iter F (h-6) y) 1) (readBit (iter F (h-6) y) 2)
    (readBit (iter F (h-6) y) 3) (readBit (iter F (h-6) y) 4)
    (readBit (iter F (h-6) y) 5) (readBit y h) ok
  have res : accept ((trace y (h-6)) ++
      (trace (iter F (h-6) y) 6 ++ [!(iter F h y).testBit 0])) = !readBit y (h-6) := step
  rw [res,Bool.not_eq_true']

def MinimumLoss (h : Nat) : Prop :=
  ∃ y, SurvivesTo y h ∧ popcount y = mu h ∧ ¬SurvivesTo y (h+1)

/-- A purely positive test at the new horizon. The weight budget uses the
new minimum, so no calculation of the previous minimum is required. -/
def Signal (h : Nat) : Prop :=
  ∃ y, 2^h ≤ y ∧ y < 2^(h+1) ∧ SurvivesTo y (h+1) ∧
    popcount y ≤ mu (h+1)+1 ∧ readBit y (h-6) = true

theorem min_small {h x : Nat} (ok : SurvivesTo x h) (eq : popcount x = mu h) :
    x < 2^h := by
  apply Nat.lt_of_not_ge
  intro ge
  have := lower ((survivesTo_mod_pow2 x h).mpr ok)
  have := popcount_mod_pow2_lt ge
  omega

theorem signal_iff {h : Nat} (hh : 6 ≤ h) : Signal h ↔ MinimumLoss h := by
  constructor
  · rintro ⟨y,lo,hi,sy,wt,b⟩
    rw [Nat.pow_succ] at hi
    let x := y-2^h
    have lt : x < 2^h := by unfold x; omega
    have rep : y = x+2^h := by unfold x; omega
    rw [rep] at sy wt b
    rw [added_mass lt] at wt
    have prev : SurvivesTo x h := by
      have old := survivesTo_mono (Nat.le_succ h) sy
      unfold SurvivesTo at old
      rw [(trace_bit_depends_on_seed_bit h x lt).1.2.2.1] at old
      exact old
    have dead : ¬SurvivesTo x (h+1) := by
      rw [drop_bit hh lt sy,b]
      decide
    by_cases high : mu (h+1) = mu h+1
    · obtain ⟨z,a,e⟩ := realizes h
      exact ⟨z,a.1,e,(allFail_iff h).mpr high z a.1 e⟩
    · have := unit_step h
      have := lower prev
      exact ⟨x,prev,by omega,dead⟩
  · rintro ⟨x,sx,wt,dead⟩
    have lt := min_small sx wt
    have sy := rescue lt sx dead
    have val : readBit (x+2^h) (h-6) ≠ false := fun e => dead ((drop_bit hh lt sy).mpr e)
    have := unit_step h
    refine ⟨_,by omega,(add_two_pow_mod_and_bits lt).1,sy,?_,?_⟩
    · rw [added_mass lt]; omega
    · cases e : readBit (x+2^h) (h-6) with
      | false => exact False.elim (val e)
      | true => rfl

/-- With the old mass budget plus one, deleting the top bit gives the
actual minimum seed that dies. -/
theorem direct {h x : Nat} (hh : 6 ≤ h) (small : x < 2^h)
    (ok : SurvivesTo (x+2^h) (h+1)) (wt : popcount (x+2^h) ≤ mu h+1)
    (bit : readBit (x+2^h) (h-6) = true) :
    SurvivesTo x h ∧ popcount x = mu h ∧ ¬SurvivesTo x (h+1) := by
  have prev := survivesTo_mono (Nat.le_succ h) ok
  unfold SurvivesTo at prev
  rw [(trace_bit_depends_on_seed_bit h x small).1.2.2.1] at prev
  have := lower (show SurvivesTo x h from prev)
  rw [added_mass small] at wt
  exact ⟨prev,by omega,by rw [drop_bit hh small ok,bit]; decide⟩

theorem signals_iff_mass : (∀ k, ∃ h, k ≤ h ∧ Signal h) ↔ MassDiverges := by
  constructor
  · intro often
    apply mass_iff_any_min.mpr
    intro k
    obtain ⟨h,le,s⟩ := often (k+6)
    obtain ⟨x,ok,e,d⟩ := (signal_iff (by omega : 6 ≤ h)).mp s
    exact ⟨h,x,by omega,ok,fun z sz => by rw [e]; exact lower sz,d⟩
  · intro md k
    obtain ⟨h,le,die⟩ := simultaneous_iff.mp md (k+6)
    obtain ⟨x,a,e⟩ := realizes h
    exact ⟨h,by omega,(signal_iff (by omega : 6 ≤ h)).mpr ⟨x,a.1,e,die x a.1 e⟩⟩

theorem jump120 : losses 119 = 42 ∧ AllFail 119 ∧ losses 120 = 43 :=
  first_jump EarlyExit.witness EarlyExit.no42

theorem jump123 : losses 122 = 43 ∧ AllFail 122 ∧ losses 123 = 44 :=
  first_jump EarlyExit.sharp43 EarlyExit.no43

#print axioms drop_bit
#print axioms direct
#print axioms signal_iff
#print axioms signals_iff_mass
#print axioms jump120
#print axioms jump123
end MassFrontier
