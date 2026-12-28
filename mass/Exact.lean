import Plateau
open Ruliology.CellularAutomata.Rule30ZeroCoastBridge
namespace MassFrontier.Plateau

theorem pool_ok : ∀ y ∈ pool, y < 2^102 ∧ popcount y = 38 ∧ SurvivesTo y 102 := by
  decide +kernel

/-- This covers arbitrarily wide seeds. A nonzero bit above the prefix
would give a prefix of weight strictly below the certified minimum. -/
theorem complete (y : Nat) : y ∈ pool ↔ popcount y ≤ 38 ∧ SurvivesTo y 102 := by
  constructor
  · intro mem
    obtain ⟨_,wt,s⟩ := pool_ok y mem
    exact ⟨by omega,s⟩
  · rintro ⟨small,s⟩
    have test := List.all_eq_true.mp covered (trace y 102)
      ((mem_acceptedWords_iff _ _).mpr ⟨trace_length y _,s⟩)
    simp only [classified, Bool.or_eq_true, decide_eq_true_eq,exact_weight] at test
    have cut := popcount_mod_pow2_le y 102
    rcases test with bad | hm
    · omega
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp hm
    obtain ⟨lt,wt,_⟩ := pool_ok z hz
    have e := (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection 102 z y []).1.mp eq
    rw [Nat.mod_eq_of_lt lt] at e
    by_cases big : 2^102 ≤ y
    · have := popcount_mod_pow2_lt big
      rw [← e] at this
      omega
    rw [Nat.mod_eq_of_lt (Nat.lt_of_not_ge big)] at e
    exact e ▸ hz

def live (h : Nat) := pool.filter fun y => decide (SurvivesTo y h)

theorem exact_list {h : Nat} (from102 : 102 ≤ h) (y : Nat) :
    y ∈ live h ↔ popcount y ≤ 38 ∧ SurvivesTo y h := by
  rw [live,List.mem_filter,complete,decide_eq_true_eq]
  exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,survivesTo_mono from102 a.2⟩,a.2⟩⟩

theorem census :
    pool.Nodup ∧ (List.range 10).map (fun i => (live (102+i)).length) =
      [8,5,2,2,2,2,1,1,1,0] := by decide +kernel

theorem no37 : NoMass 37 102 := by
  intro y hy s
  have := (pool_ok y ((complete y).mpr ⟨by omega,s⟩)).2.1
  omega

theorem no38 : NoMass 38 111 := by
  intro y hy s
  have mem := (exact_list (by decide : 102 ≤ 111) y).mpr ⟨hy,s⟩
  rw [show live 111 = [] by decide +kernel] at mem
  contradiction

theorem last : ¬ NoMass 38 110 := by
  intro bad
  exact bad 343533199256979670105602359638 (by decide +kernel) (by decide +kernel)

theorem mass38 {h : Nat} (lo : 102 ≤ h) (hi : h ≤ 110) : mu h = 38 := by
  have lb := (noMass_iff 37 h).mp (noMass_mono (Nat.le_refl _) lo no37)
  have ub : ¬ NoMass 38 h := fun no => last (noMass_mono (Nat.le_refl _) hi no)
  rw [noMass_iff] at ub
  omega

def Dies (h : Nat) : Prop :=
  ∃ y, SurvivesTo y h ∧ popcount y = mu h ∧ ¬ SurvivesTo y (h+1)

theorem schedule {h : Nat} (lo : 102 ≤ h) (hi : h ≤ 110) :
    Dies h ↔ h = 102 ∨ h = 103 ∨ h = 107 ∨ h = 110 := by
  have iff' : Dies h ↔ (live h).any (fun y => decide (¬ SurvivesTo y (h+1))) = true := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨y,s,wt,d⟩
      rw [mass38 lo hi] at wt
      exact ⟨y,(exact_list lo y).mpr ⟨by omega,s⟩,decide_eq_true d⟩
    · rintro ⟨y,mem,d⟩
      obtain ⟨le,s⟩ := (exact_list lo y).mp mem
      have := lower s
      have := mass38 lo hi
      exact ⟨y,s,by omega,of_decide_eq_true d⟩
  rw [iff']
  have casesH : h = 102 ∨ h = 103 ∨ h = 104 ∨ h = 105 ∨ h = 106 ∨ h = 107 ∨
      h = 108 ∨ h = 109 ∨ h = 110 := by omega
  rcases casesH with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem odd_sharp :
    (∀ y, SurvivesTo y 105 → ¬SurvivesTo y 106 → 39 ≤ popcount y) ∧
    ∃ y, SurvivesTo y 105 ∧ ¬ SurvivesTo y 106 ∧ popcount y = 39 := by
  have m := mass38 (by decide : 102 ≤ 105) (by decide)
  have bound : ∀ y, SurvivesTo y 105 → ¬SurvivesTo y 106 → 39 ≤ popcount y := by
    intro y s d
    have := lower s
    apply Nat.le_of_not_lt
    intro lt
    have bad := (schedule (by decide : 102 ≤ 105) (by decide)).mp ⟨y,s,by omega,d⟩
    omega
  obtain ⟨y,s,ub,d⟩ := odd_near 105 (by decide)
  have := bound y s d
  exact ⟨bound,y,s,d,by omega⟩

theorem jump111 : losses 110 = 38 ∧ AllFail 110 ∧ losses 111 = 39 :=
  first_jump last no38

#print axioms census
#print axioms schedule
#print axioms odd_sharp
#print axioms jump111
end MassFrontier.Plateau
