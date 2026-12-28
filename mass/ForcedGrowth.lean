import Ruliology.CellularAutomata.Rule30ZeroCoastBridge
open Ruliology.CellularAutomata.Rule30ZeroCoastBridge

/-!
# Forcing initial mass on arbitrary binary prefix cylinders
force n h y r checks that surviving n further observations after an h-bit
prefix y requires at least r additional initial live bits. A dead prefix
needs no descendants. A single missing bit only requires checking y itself.
-/
namespace ForcedGrowth

def force : Nat → Nat → Nat → Nat → Bool
  | _, _, _, 0 => true
  | n, h, y, 1 => decide (¬ SurvivesTo y (h+n))
  | 0, h, y, _+2 => decide (¬ SurvivesTo y h)
  | n+1, h, y, r+2 =>
    if SurvivesTo y h then
      force n (h+1) y (r+2) && force n (h+1) (y+2^h) (r+1)
    else true

def Required (n h y r : Nat) : Prop :=
  ∀ z, z % 2^h = y → SurvivesTo z (h+n) → popcount y + r ≤ popcount z

theorem one (n h y : Nat) (lt : y < 2^h) :
    Required n h y 1 ↔ ¬ SurvivesTo y (h+n) := by
  constructor
  · intro req hs
    have := req y (Nat.mod_eq_of_lt lt) hs
    omega
  · intro dead z hz hs
    by_cases l : z < 2^h
    · rw [Nat.mod_eq_of_lt l] at hz
      exact False.elim (dead (hz ▸ hs))
    · rw [← hz]
      exact popcount_mod_pow2_lt (Nat.le_of_not_gt l)

theorem lift_bit {h y : Nat} (lt : y < 2^h) :
    popcount (y+2^h) = popcount y + 1 := by
  obtain ⟨l,e,_,b⟩ := add_two_pow_mod_and_bits lt
  have t := popcount_mod_pow2_succ (y+2^h) h
  rwa [Nat.mod_eq_of_lt l,e,b,ite_eq_left rfl] at t

theorem split_bit {z h y : Nat} (hz : z % 2^h = y) :
    z % 2^(h+1) = y ∨ z % 2^(h+1) = y+2^h := by
  have e := Nat.mod_mod_of_dvd z (Nat.pow_dvd_pow 2 (Nat.le_succ h))
  rw [hz] at e
  have l := Nat.mod_lt z (Nat.pow_pos (n := h+1) (by decide : 0 < 2))
  rw [Nat.pow_succ] at l e ⊢
  by_cases small : z % (2^h * 2) < 2^h
  · left; rwa [Nat.mod_eq_of_lt small] at e
  · right
    rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt small), Nat.mod_eq_of_lt (by omega)] at e
    omega

theorem fork (n h y r : Nat) (lt : y < 2^h) :
    Required (n+1) h y (r+1) ↔
    Required n (h+1) y (r+1) ∧ Required n (h+1) (y+2^h) r := by
  have e : h+(n+1) = h+1+n := by omega
  have reduce (z : Nat) := Nat.mod_mod_of_dvd z (Nat.pow_dvd_pow 2 (Nat.le_succ h))
  constructor
  · intro req
    constructor
    · intro z hz hs
      apply req z _ (e.symm ▸ hs)
      rw [← reduce z,hz,Nat.mod_eq_of_lt lt]
    · intro z hz hs
      have eq : z % 2^h = y := by rw [← reduce z,hz,(add_two_pow_mod_and_bits lt).2.1]
      have := req z eq (e.symm ▸ hs)
      rw [lift_bit lt]
      omega
  · rintro ⟨left,right⟩ z hz hs
    rw [e] at hs
    rcases split_bit hz with a | b
    · exact left z a hs
    · have hi := right z b hs
      rw [lift_bit lt] at hi
      omega

theorem correct (n h y r : Nat) (lt : y < 2^h) :
    force n h y r = true ↔ Required n h y r := by
  induction n generalizing h y r
  all_goals
    have zero (k : Nat) : Required k h y 0 := by
      intro z hz _
      rw [Nat.add_zero, ← hz]
      exact popcount_mod_pow2_le z h
    cases r
    · exact iff_of_true (by simp [force]) (zero _)
    rename_i r
    cases r
    · simp only [force,decide_eq_true_eq,one _ _ _ lt]
  case zero.succ.succ r =>
    rw [force,decide_eq_true_eq]
    constructor
    · intro dead z hz hs
      have pre := (survivesTo_mod_pow2 z h).mpr hs
      rw [hz] at pre
      contradiction
    · intro req hs
      have := req y (Nat.mod_eq_of_lt lt) hs
      omega
  case succ.succ.succ n ih r =>
    rw [force]
    split
    · rw [Bool.and_eq_true,ih _ _ _ (Nat.lt_of_lt_of_le lt
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ h))),
        ih _ _ _ (add_two_pow_mod_and_bits lt).1, fork n h y _ lt]
    · rename_i dead
      apply iff_of_true rfl
      intro z hz hs
      have pre := (survivesTo_mod_pow2 z h).mpr (survivesTo_mono (by omega) hs)
      rw [hz] at pre
      contradiction

/-- The extra mass really occurs in positions h through h+n-1. -/
theorem local_gain (n h z r : Nat)
    (ok : force n h (z % 2^h) r = true) (surv : SurvivesTo z (h+n)) :
    popcount (z % 2^h) + r ≤ popcount (z % 2^(h+n)) := by
  apply (correct n h _ r (Nat.mod_lt z (Nat.pow_pos (by decide)))).mp ok
  · exact Nat.mod_mod_of_dvd z (Nat.pow_dvd_pow 2 (by omega))
  · exact (survivesTo_mod_pow2 _ _).mpr surv

/-- Compose two windows. The second obligation need only cover extensions
that have not yet paid the total number of bits required. -/
theorem compose (h y n k r s : Nat) (lt : y < 2^h)
    (first : force n h y r = true)
    (next : ∀ u, u < 2^(h+n) → u % 2^h = y → SurvivesTo u (h+n) →
      popcount y + r ≤ popcount u → popcount u < popcount y + r + s →
      force k (h+n) u (popcount y + r + s - popcount u) = true) :
    force (n+k) h y (r+s) = true := by
  apply (correct _ _ _ _ lt).mpr
  intro z hz hs
  rw [← Nat.add_assoc] at hs
  have short := survivesTo_mono (show h+n ≤ h+n+k by omega) hs
  have low := local_gain n h z r (by rwa [hz]) short
  rw [hz] at low
  have u := Nat.mod_lt z (Nat.pow_pos (n := h+n) (by decide : 0 < 2))
  have compat : z % 2^(h+n) % 2^h = y := by
    rw [Nat.mod_mod_of_dvd z (Nat.pow_dvd_pow 2 (by omega : h ≤ h+n)),hz]
  by_cases paid : popcount y + r + s ≤ popcount (z % 2^(h+n))
  · have := popcount_mod_pow2_le z (h+n)
    omega
  have c := next _ u compat ((survivesTo_mod_pow2 _ _).mpr short) low (Nat.lt_of_not_ge paid)
  have extra := (correct k (h+n) _ _ u).mp c z rfl hs
  omega

/-- For a global bound each prefix owes only its own remaining deficit. -/
def cover (h n m : Nat) :=
  (survivingSeeds h).all (fun y => force n h y (m+1-popcount y))

theorem cover_iff (h n m : Nat) : cover h n m = true ↔ NoMass m (h+n) := by
  rw [cover,List.all_eq_true]
  constructor
  · intro all z cheap hs
    have mem := (mem_survivingSeeds_iff_and_survivesTo_iff h z).2.mp
      (survivesTo_mono (by omega) hs)
    have gain := local_gain _ _ _ _ (all _ mem) hs
    have := popcount_mod_pow2_le z (h+n)
    omega
  · intro ban y mem
    obtain ⟨lt,_⟩ := (mem_survivingSeeds_iff_and_survivesTo_iff h y).1.mp mem
    apply (correct _ _ _ _ lt).mpr
    intro z hz hs
    have lower := Nat.lt_of_not_ge (fun le => ban z le hs)
    have upper := popcount_mod_pow2_le z h
    rw [hz] at upper
    omega

/-- A single finite horizon with a proved lower bound. -/
def FloorAt (h m : Nat) : Prop := ∀ y, SurvivesTo y h → m ≤ popcount y

theorem raise_iff (h n m : Nat) (floor : FloorAt h m) :
    NoMass m (h+n) ↔ ∀ y, y < 2^h → SurvivesTo y h → popcount y = m →
      ¬ SurvivesTo y (h+n) := by
  constructor
  · intro ban y _ _ eq
    exact ban y (by omega)
  · intro exits
    apply (cover_iff h n m).mp
    rw [cover,List.all_eq_true]
    intro y mem
    obtain ⟨lt,hs⟩ := (mem_survivingSeeds_iff_and_survivesTo_iff h y).1.mp mem
    have low := floor y hs
    by_cases eq : popcount y = m
    · rw [show m+1-popcount y = 1 by omega,correct _ _ _ _ lt,one _ _ _ lt]
      exact exits _ lt hs eq
    · rw [show m+1-popcount y = 0 by omega]
      simp [force]

end ForcedGrowth
#print axioms ForcedGrowth.correct
#print axioms ForcedGrowth.local_gain
#print axioms ForcedGrowth.compose
#print axioms ForcedGrowth.cover_iff
#print axioms ForcedGrowth.raise_iff
