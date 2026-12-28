import MassFrontier

/-! Count low-mass returns by pairing distant subintervals.
Uses the empty-band spacing idea from the Formalize chat's ResetSpacing. -/
open Ruliology.CellularAutomata.Rule30ZeroBoundary.IntegerForm
open Ruliology.CellularAutomata.Rule30ZeroCoastBridge
namespace MassFrontier

def massAt (x b : Nat) := popcount (x % 2^b)

theorem monoWidth {a b : Nat} (ab : a ≤ b) (x : Nat) : massAt x a ≤ massAt x b := by
  have p := popcount_mod_pow2_le (x % 2^b) a
  rwa [Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 ab)] at p

private theorem narrow {a b x : Nat} (ab : a ≤ b)
    (flat : massAt x b ≤ massAt x a) : x % 2^b < 2^a := by
  apply Nat.lt_of_not_ge
  intro big
  have p := popcount_mod_pow2_lt big
  rw [Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 ab)] at p
  exact Nat.not_lt_of_ge flat p

theorem spacing {a b x d : Nat} (lo : a ≤ d) (hi : a + 2*d ≤ b)
    (pos : 0 < massAt x a) (flat : massAt x b ≤ massAt x a) :
    massAt (iter F d x) a < massAt (iter F d x) b := by
  let z := x % 2^b
  have small : z < 2^a := narrow (by omega) flat
  have nz : 0 < z := by
    have h : 0 < popcount z := Nat.lt_of_lt_of_le pos (monoWidth (by omega : a ≤ b) x)
    by_cases hz : z = 0
    · rw [hz,popcount_zero] at h; omega
    · omega
  obtain ⟨p,bit,top⟩ := exists_top_bit_of_pos z nz
  have pa : p < a := by
    apply Nat.lt_of_not_ge
    intro le
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small
      (Nat.pow_le_pow_right (by decide) le))] at bit
    contradiction
  have same : iter F d x % 2^(p+d+1) = iter F d z % 2^(p+d+1) := by
    rw [iter_F_mod_pow2, iter_F_mod_pow2 d z]
    unfold z
    rw [Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 (by omega : p+d+1+d ≤ b))]
  have key := (iter_F_top_bit_spec bit top d).1
  apply Nat.lt_of_not_ge
  intro other
  have small' := narrow (by omega : a ≤ b) other
  have mid : iter F d x % 2^(p+d+1) < 2^(p+d) := by
    rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : p+d+1 ≤ b))]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.lt_of_lt_of_le small'
      (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [same] at mid
  have off := Nat.testBit_lt_two_pow mid
  rw [Nat.testBit_mod_two_pow] at off
  simp [key] at off

/-- Count marked times in [s,s+n) whose low b bits have weight at most M. -/
def count (x : Nat → Nat) (P : Nat → Prop) [DecidablePred P] (b M s : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => count x P b M s n + (if P (s+n) ∧ massAt (x (s+n)) b ≤ M then 1 else 0)

section
variable (x : Nat → Nat) (P : Nat → Prop) [DecidablePred P]

theorem count_add (b M s n l : Nat) : count x P b M s (n+l) =
    count x P b M s n + count x P b M (s+n) l := by
  induction l with
  | zero => simp [count]
  | succ l ih =>
    conv => rhs; rhs; rw [count]
    rw [← Nat.add_assoc, count, ih]
    simp only [Nat.add_assoc]

theorem count_bound (b M s n : Nat) : count x P b M s n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [count]; split <;> omega

theorem count_le (a b M N s n : Nat)
    (imp : ∀ t, s ≤ t → t < s+n → P t → massAt (x t) b ≤ N → massAt (x t) a ≤ M) :
    count x P b N s n ≤ count x P a M s n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have prev := ih (fun t ht hu => imp t ht (by omega))
    have step := imp (s+n) (by omega) (by omega)
    rw [count,count]
    by_cases ok : P (s+n) ∧ massAt (x (s+n)) b ≤ N
    · rw [ite_eq_left ok, ite_eq_left (And.intro ok.1 (step ok.1 ok.2))]; omega
    · rw [ite_eq_right ok]; omega

theorem count_empty (b M s n : Nat)
    (none : ∀ t, s ≤ t → t < s+n → P t → M < massAt (x t) b) :
    count x P b M s n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count, ih (fun t ht hu => none t ht (by omega))]
    have h := none (s+n) (by omega) (by omega)
    split
    · rename_i e; have := h e.1; omega
    · rfl

def Gain (a s : Nat) : Prop :=
  ∀ t, s ≤ t → t < s+a → P t → massAt (x t) (3*a) < massAt (x t) (3*(6*a))

omit [DecidablePred P] in
theorem pair_gain (orb : ∀ i d, iter F d (x i) = x (i+d)) (a s : Nat)
    (nz : ∀ t, P t → 0 < massAt (x t) (3*a)) :
    Gain x P a s ∨ Gain x P a (s+4*a) := by
  apply Classical.or_iff_not_imp_left.mpr
  intro left j hj ej pj
  apply Nat.lt_of_not_ge
  intro flat
  apply left
  intro i hi ei pi
  apply Nat.lt_of_not_ge
  intro flat'
  have h := spacing (d := j-i) (by omega) (by omega) (nz i pi) flat'
  rw [orb, Nat.add_sub_of_le (by omega : i ≤ j)] at h
  omega

theorem six_blocks (b M s a : Nat) :
    count x P b M s (6*a) =
      count x P b M s a + count x P b M (s+a) a +
      count x P b M (s+2*a) a + count x P b M (s+3*a) a +
      count x P b M (s+4*a) a + count x P b M (s+5*a) a := by
  rw [show 6*a = a+a+a+a+a+a by omega]
  repeat rw [count_add]
  simp only [show a+a = 2*a by omega,show 2*a+a = 3*a by omega,
    show 3*a+a = 4*a by omega,show 4*a+a = 5*a by omega]

/-- For any marked rows having mass at least m in their first 3a bits,
at most a * 2^r * 5^n of every a * 6^n consecutive times are marked
with mass at most m+r in their first 3a * 6^n bits. -/
theorem density (orb : ∀ i d, iter F d (x i) = x (i+d))
    (a m : Nat) (pos : 0 < m) (base : ∀ t, P t → m ≤ massAt (x t) (3*a))
    (n r s : Nat) :
    count x P (3*(a*6^n)) (m+r) s (a*6^n) ≤ a * 2^r * 5^n := by
  induction n generalizing r s with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one]
    exact Nat.le_trans (count_bound _ _ _ _ _ _) (Nat.le_mul_of_pos_right a (Nat.pow_pos (by decide)))
  | succ n ih =>
    let A := a*6^n
    let C := fun u => count x P (3*(6*A)) (m+r) u A
    let D := a * 2^r * 5^n
    have big : a ≤ A := Nat.le_mul_of_pos_right a (Nat.pow_pos (by decide))
    have low (t : Nat) (p : P t) := Nat.le_trans (base t p)
      (monoWidth (by omega : 3*a ≤ 3*A) (x t))
    have ordinary (u : Nat) : C u ≤ D := by
      exact Nat.le_trans (count_le x P (3*A) _ _ _ _ _ (fun t _ _ _ h =>
        Nat.le_trans (monoWidth (by omega) _) h)) (ih r u)
    have good (u : Nat) (g : Gain x P A u) : 2 * C u ≤ D := by
      cases r with
      | zero =>
        have z : C u = 0 := count_empty x P _ _ _ _ (fun t ht et pt =>
          Nat.lt_of_le_of_lt (low t pt) (g t ht et pt))
        rw [z]; omega
      | succ r =>
        have h := Nat.le_trans (count_le x P (3*A) (3*(6*A)) (m+r) (m+(r+1)) u A
          (fun t ht et pt h => by have := g t ht et pt; omega)) (ih r u)
        unfold C D
        rw [Nat.pow_succ, ← Nat.mul_assoc a (2^r) 2, Nat.mul_right_comm _ 2, Nat.mul_comm _ 2]
        exact Nat.mul_le_mul_left 2 h
    have paired (u : Nat) : 2*C u + 2*C (u+4*A) ≤ 3*D := by
      have h1 := ordinary u
      have h2 := ordinary (u+4*A)
      rcases pair_gain x P orb A u (fun t p => Nat.lt_of_lt_of_le pos (low t p)) with h | h
      · have := good _ h; omega
      · have := good _ h; omega
    have p := paired s
    have q := paired (s+A)
    rw [show s+A+4*A = s+5*A by omega] at q
    have u := ordinary (s+2*A)
    have v := ordinary (s+3*A)
    rw [show a*6^(n+1) = 6*A by unfold A; rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_comm _ 6],
        six_blocks,Nat.pow_succ,← Nat.mul_assoc _ (5^n) 5]
    change C s + C (s+A) + C (s+2*A) + C (s+3*A) + C (s+4*A) + C (s+5*A) ≤ D*5
    omega
end

/-- B35 resets that have at least 100 available observations. -/
def Ready (y t : Nat) : Prop := SurvivesTo (iter F t y) 100

instance (y : Nat) : DecidablePred (Ready y) :=
  fun t => inferInstanceAs (Decidable (SurvivesTo (iter F t y) 100))

theorem low_returns (y n r s : Nat) :
    count (fun t => iter F t y) (Ready y) (3*(34*6^n)) (37+r) s (34*6^n)
      ≤ 34 * 2^r * 5^n := by
  apply density _ _ (fun i d => (iter_F_add i d y).symm) 34 37 (by decide)
  intro t ht
  have passed := (survivesTo_mod_pow2 (iter F t y) 100).mpr ht
  have heavy : 37 ≤ massAt (iter F t y) 100 :=
    Nat.lt_of_not_ge (fun small => no36 _ small passed)
  exact Nat.le_trans heavy (monoWidth (by decide) _)

/-- A surviving seed supplies a marked time in each ten consecutive ticks
where 100 further observations remain available. -/
theorem ready_often {s y : Nat} (hs : SurvivesTo y (s+109)) :
    ∃ t, s ≤ t ∧ t < s+10 ∧ Ready y t := by
  let r := (s+1)/2
  obtain ⟨d,hd,_,ok,_⟩ := survivesTo_exists_reset_in_five_even_steps y r 100
    (by decide) (survivesTo_mono (by unfold r; omega) hs)
  exact ⟨2*(r+d),by unfold r; omega,by unfold r; omega,ok⟩

/-- A finite prefix suffices. One tick of lookahead ensures a live bit
among the first two positions at each time in the interval. -/
theorem finite_rows (y n r s : Nat) (surv : SurvivesTo y (s+6^n+1)) :
    count (fun t => iter F t y) (fun _ => True) (3*6^n) (1+r) s (6^n)
      ≤ 2^r * 5^n := by
  have base (t : Nat) (ht : t < s+6^n) : 1 ≤ massAt (iter F t y) (3*1) := by
    obtain ⟨g,_,h⟩ := (survivesTo_iff_prefB35 y (t+2)).mp (survivesTo_mono (by omega) surv)
    have nz : iter F t y % 2^2 ≠ 0 := by
      intro dead
      have first : (iter F t y).testBit 0 = false := by
        have e := congrArg (fun z : Nat => z.testBit 0) dead
        simp only [Nat.testBit_mod_two_pow, Nat.zero_testBit] at e
        exact e
      have second : (iter F t y).testBit 1 = false := by
        have e := congrArg (fun z : Nat => z.testBit 1) dead
        simp only [Nat.testBit_mod_two_pow, Nat.zero_testBit] at e
        exact e
      have next : (iter F (t+1) y).testBit 0 = false := by
        rw [iter,testBit_F_zero,first,second]; rfl
      have ht := h t (by omega)
      have hu := h (t+1) (by omega)
      simp only [first,next,Ruliology.CellularAutomata.Rule30SpacingRenormalization.boundary] at ht hu
      split at ht <;> split at hu <;> first | contradiction | omega
    have p : 0 < massAt (iter F t y) 2 := popcount_pos (by omega)
    exact Nat.le_trans p (monoWidth (by decide) _)
  have convert (l : Nat) (hl : l ≤ 6^n) :
      count (fun t => iter F t y) (fun _ => True) (3*6^n) (1+r) s l =
      count (fun t => iter F t y) (fun t => t < s+6^n) (3*6^n) (1+r) s l := by
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [count,count,ih (by omega)]
      simp [show s+l < s+6^n by omega]
  rw [convert _ (by omega)]
  simpa using density (fun t => iter F t y) (fun t => t < s+6^n)
    (fun i d => (iter_F_add i d y).symm) 1 1 (by decide) base n r s

theorem all_rows (y : Nat) (surv : ∀ h, SurvivesTo y h) (n r s : Nat) :
    count (fun t => iter F t y) (fun _ => True) (3*6^n) (1+r) s (6^n)
      ≤ 2^r * 5^n := finite_rows y n r s (surv _)

#print axioms finite_rows

#print axioms low_returns
#print axioms ready_often
#print axioms all_rows
end MassFrontier
