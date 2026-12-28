import Leader
import MassFrontier

/-! Each simultaneous failure of the lightest seeds costs precisely one bit. -/
open Ruliology.CellularAutomata
open Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
namespace MassFrontier

private theorem extendRest (w : List Bool) (o : Bool) (a : Nat) (ha : a < 5)
    (s : acceptRest o a w = true) :
    ∃ b, acceptRest o a (w ++ [b]) = true := by
  induction w generalizing o a with
  | nil =>
    have e : ∀ n : Nat, n < 5 → ∀ p : Bool,
        ∃ b : Bool, acceptRest p n [b] = true := by decide
    exact e a ha o
  | cons x w ih =>
    cases o with
    | true =>
      simp only [acceptRest, Bool.and_eq_true] at s
      obtain ⟨b,hb⟩ := ih false a ha s.2
      exact ⟨b,by simp [acceptRest,s.1,hb]⟩
    | false =>
      simp only [acceptRest] at s
      cases hg : gateNext a (!x) with
      | none => simp [hg] at s
      | some a' =>
        have bound : ∀ n : Nat, n < 5 → ∀ b : Bool,
            ((gateNext n b).getD 0) < 5 := by decide
        have h := bound a ha (!x)
        rw [hg] at h s
        obtain ⟨b,hb⟩ := ih true a' h s
        exact ⟨b,by simp [acceptRest,hg,hb]⟩

private theorem extend (w : List Bool) (s : accept w = true) :
    ∃ b, accept (w ++ [b]) = true := by
  cases w with
  | nil => exact ⟨false,rfl⟩
  | cons x w =>
    simp only [accept,Bool.and_eq_true] at s
    obtain ⟨b,hb⟩ := extendRest w true 0 (by decide) s.2
    exact ⟨b,by simp [accept,hb,s.1]⟩

theorem added_mass {h y : Nat} (small : y < 2^h) :
    popcount (y+2^h) = popcount y + 1 := by
  obtain ⟨lt,modEq,_,bit⟩ := add_two_pow_mod_and_bits small
  have e := popcount_mod_pow2_succ (y+2^h) h
  rwa [Nat.mod_eq_of_lt lt,modEq,bit,ite_eq_left rfl] at e

theorem rescue {h y : Nat} (small : y < 2^h) (s : SurvivesTo y h)
    (dead : ¬ SurvivesTo y (h+1)) : SurvivesTo (y+2^h) (h+1) := by
  obtain ⟨b,hb⟩ := extend (trace y h) s
  obtain ⟨_,_,eq,flip⟩ := (trace_bit_depends_on_seed_bit h y small).1
  unfold Rule30PeriodTwoWidth13.tr at flip
  unfold SurvivesTo at dead ⊢
  rw [trace_succ_right] at dead ⊢
  rw [eq,flip]
  cases e : (iter F h y).testBit 0 <;> cases b <;> simp_all

/-- An odd observation is forced. Of two seeds differing only at the newly
exposed bit, exactly one passes, provided their common prefix passes. -/
theorem forced_odd {h y : Nat} (odd : h % 2 = 1) (small : y < 2^h)
    (s : SurvivesTo y h) :
    SurvivesTo (y+2^h) (h+1) ↔ ¬ SurvivesTo y (h+1) := by
  have forced (z : Nat) (hz : SurvivesTo z (h+1)) :
      (iter F h z).testBit 0 = true := by
    obtain ⟨g,_,matchBits⟩ := (survivesTo_iff_prefB35 z _).mp hz
    exact (matchBits h (by omega)).trans (by simp [Rule30SpacingRenormalization.boundary,odd])
  refine ⟨fun both sy => ?_,rescue small s⟩
  have diff := (trace_bit_depends_on_seed_bit h y small).1.2.2.2
  unfold Rule30PeriodTwoWidth13.tr at diff
  rw [forced _ both,forced _ sy] at diff
  contradiction

noncomputable def mu (h : Nat) := popcount (Classical.choose (exists_leader h))

theorem realizes (h : Nat) : ∃ y, Leader h y ∧ popcount y = mu h :=
  ⟨_,Classical.choose_spec (exists_leader h),rfl⟩

theorem lower {h y : Nat} (s : SurvivesTo y h) : mu h ≤ popcount y := by
  obtain ⟨x,a,eq⟩ := realizes h
  have := a.2 y s
  omega

def AllFail (h : Nat) : Prop :=
  ∀ y, SurvivesTo y h → popcount y = mu h → ¬ SurvivesTo y (h+1)

theorem unit_step (h : Nat) : mu h ≤ mu (h+1) ∧ mu (h+1) ≤ mu h + 1 := by
  obtain ⟨z,az,ez⟩ := realizes (h+1)
  obtain ⟨y,ay,ey⟩ := realizes h
  constructor
  · rw [← ez]
    exact lower (survivesTo_mono (by omega) az.1)
  · by_cases s : SurvivesTo y (h+1)
    · have := lower s
      omega
    · have b := bounded ay
      have := lower (rescue b ay.1 s)
      rw [added_mass b] at this
      omega

theorem allFail_iff (h : Nat) : AllFail h ↔ mu (h+1) = mu h + 1 := by
  have := unit_step h
  constructor
  · intro all
    obtain ⟨y,a,e⟩ := realizes (h+1)
    have ne : popcount y ≠ mu h :=
      fun eq => all y (survivesTo_mono (by omega) a.1) eq a.1
    omega
  · intro eq y _ e s
    have := lower s
    omega

/-- Precisely at a simultaneous loss, the lightest layer at the new
horizon contains a seed occupying the newly visible bit. -/
theorem top_iff (h : Nat) : AllFail h ↔ ∃ y, SurvivesTo y (h+1) ∧
    popcount y = mu (h+1) ∧ 2^h ≤ y := by
  constructor
  · intro all
    obtain ⟨x,a,e⟩ := realizes h
    exact ⟨x+2^h,rescue (bounded a) a.1 (all x a.1 e),
      by rw [added_mass (bounded a), e, (allFail_iff h).mp all],by omega⟩
  · rintro ⟨y,s,e,big⟩
    have p := lower ((survivesTo_mod_pow2 y h).mpr (survivesTo_mono (by omega) s))
    have := popcount_mod_pow2_lt big
    have := unit_step h
    exact (allFail_iff h).mpr (by omega)

/-- At every odd step a failing seed exists within one of the minimum.
The extra bit in the second case lies just beyond the old horizon. -/
theorem odd_near (h : Nat) (odd : h % 2 = 1) :
    ∃ y, SurvivesTo y h ∧ popcount y ≤ mu h + 1 ∧ ¬ SurvivesTo y (h+1) := by
  obtain ⟨y,a,e⟩ := realizes h
  by_cases s : SurvivesTo y (h+1)
  · have b := bounded a
    have prev : SurvivesTo (y+2^h) h := by
      unfold SurvivesTo
      rw [(trace_bit_depends_on_seed_bit h y b).1.2.2.1]
      exact a.1
    exact ⟨_,prev,by rw [added_mass b,e]; exact Nat.le_refl _, fun surv => (forced_odd odd b a.1).mp surv s⟩
  · exact ⟨y,a.1,by omega,s⟩

open Classical in
noncomputable def losses : Nat → Nat
  | 0 => 0
  | h+1 => losses h + (if AllFail h then 1 else 0)

theorem noMass_iff (m h : Nat) : NoMass m h ↔ m < mu h := by
  constructor
  · intro no
    obtain ⟨y,a,e⟩ := realizes h
    exact Nat.lt_of_not_ge fun le => no y (by omega) a.1
  · intro lt y le s
    have := lower s
    omega

theorem losses_eq (h : Nat) : losses h = mu h := by
  induction h with
  | zero =>
    have := lower (show SurvivesTo 0 0 by decide)
    rw [popcount_zero] at this
    rw [losses]; omega
  | succ h ih =>
    rw [losses,ih]
    have := unit_step h
    split <;> rename_i e <;> rw [allFail_iff] at e <;> omega

theorem first_jump {m k : Nat} (prev : ¬ NoMass m k) (next : NoMass m (k+1)) :
    losses k = m ∧ AllFail k ∧ losses (k+1) = m+1 := by
  rw [noMass_iff] at prev next
  rw [losses_eq, losses_eq, allFail_iff]
  have := unit_step k
  omega

theorem count72 : losses 71 = 25 ∧ AllFail 71 ∧ losses 72 = 26 :=
  first_jump sharp25 no25

theorem count100 : losses 99 = 36 ∧ AllFail 99 ∧ losses 100 = 37 :=
  first_jump sharp36 no36

theorem simultaneous_iff : MassDiverges ↔ ∀ k, ∃ h, k ≤ h ∧ AllFail h := by
  constructor
  · intro md k
    obtain ⟨H,no⟩ := md (mu k)
    rw [noMass_iff] at no
    apply Classical.byContradiction
    intro never
    have bound (j : Nat) : mu (k+j) = mu k := by
      induction j with
      | zero => rfl
      | succ j ih =>
        have ne : ¬ AllFail (k+j) := fun a => never ⟨_,by omega,a⟩
        rw [allFail_iff] at ne
        have := unit_step (k+j)
        change mu (k+j+1) = mu k
        omega
    obtain ⟨y,a,e⟩ := realizes (k+H)
    have := lower (survivesTo_mono (by omega : H ≤ k+H) a.1)
    have := bound H
    omega
  · intro often
    apply mass_iff_any_min.mpr
    intro k
    obtain ⟨h,le,all⟩ := often k
    obtain ⟨y,a,e⟩ := realizes h
    exact ⟨h,y,le,a.1,fun z sz => by rw [e]; exact lower sz, all y a.1 e⟩

#print axioms forced_odd
#print axioms odd_near
#print axioms top_iff
#print axioms count72
#print axioms count100
#print axioms simultaneous_iff
end MassFrontier
