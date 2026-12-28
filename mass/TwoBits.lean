import ForcedGrowth
open Ruliology.CellularAutomata.Rule30ZeroCoastBridge
namespace ForcedGrowth

/-- Use the shortest bit string representing y. The empty word represents zero. -/
def width (y : Nat) := if y = 0 then 0 else y.log2+1

theorem width_lt (y : Nat) : y < 2^(width y) := by
  unfold width
  split
  · subst y; decide
  · rename_i h; exact (Nat.log2_lt h).mp (Nat.lt_succ_self _)

theorem width_le {y k : Nat} (h : y < 2^k) : width y ≤ k := by
  unfold width
  split
  · omega
  · rename_i hn; exact (Nat.log2_lt hn).mpr h

/-- Only prefixes known to reject their zero-padded continuation are tested.
The deadline may depend on the prefix; no uniform rate is assumed. -/
def TwoBits (m : Nat) : Prop :=
  ∀ y : Nat, m ≤ popcount y → SurvivesTo y (width y) →
    (∃ H, ¬ SurvivesTo y H) → ∃ n, force n (width y) y 2 = true

theorem two_of_divergence (m : Nat) (md : MassDiverges) : TwoBits m := by
  intro y _ _ _
  obtain ⟨H,ban⟩ := md (popcount y+1)
  refine ⟨H,(correct H _ y 2 (width_lt y)).mpr ?_⟩
  intro z _ hs
  have := Nat.lt_of_not_ge (fun small => ban z small (survivesTo_mono (by omega) hs))
  omega

/-- Any single additional bit gives a finite seed which must fail if
the lower seed has a two-bit certificate. -/
theorem singleton_fails {y n : Nat} (ok : force n (width y) y 2 = true)
    (k : Nat) (hk : y < 2^k) : ¬ SurvivesTo (y+2^k) (width y+n) := by
  intro hs
  have e : (y+2^k) % 2^(width y) = y := by
    rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (width_le hk)),
      (add_two_pow_mod_and_bits hk).2.1,Nat.mod_eq_of_lt (width_lt y)]
  have bad := (correct n _ y 2 (width_lt y)).mp ok _ e hs
  rw [lift_bit hk] at bad
  omega

/-- Strip the highest bit. A one-bit extension of a seed already known
to fail is the only new case in the induction. -/
theorem divergence_of_two {m H : Nat} (base : NoMass m H) (two : TwoBits m) :
    MassDiverges := by
  apply finite_seeds_terminate_iff_mass_diverges.mp
  intro z
  induction z using Nat.strongRecOn with
  | ind z ih =>
    by_cases cheap : popcount z ≤ m
    · exact ⟨H,base z cheap⟩
    have nz : z ≠ 0 := by
      intro e
      rw [e,popcount_zero] at cheap
      omega
    let k := z.log2
    let y := z % 2^k
    have lt : y < 2^k := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have lo : 2^k ≤ z := Nat.log2_self_le nz
    have hi : z < 2^(k+1) := (Nat.log2_lt nz).mp (Nat.lt_succ_self _)
    have e : z = y+2^k := by
      have h := split_bit (z := z) (h := k) (y := y) rfl
      rw [Nat.mod_eq_of_lt hi] at h
      omega
    have dead := ih y (by omega)
    have mass := lift_bit lt
    rw [← e] at mass
    have modEq : z % 2^(width y) = y := by
      rw [← Nat.mod_mod_of_dvd z (Nat.pow_dvd_pow 2 (width_le lt))]
      exact Nat.mod_eq_of_lt (width_lt y)
    by_cases ok : SurvivesTo y (width y)
    · obtain ⟨n,proof⟩ := two y (by omega) ok dead
      exact ⟨width y+n,by rw [e]; exact singleton_fails proof k lt⟩
    · refine ⟨width y,fun h => ok ?_⟩
      have a := (survivesTo_mod_pow2 z (width y)).mpr h
      rwa [modEq] at a

theorem two_iff {m H : Nat} (base : NoMass m H) :
    TwoBits m ↔ MassDiverges :=
  ⟨divergence_of_two base,two_of_divergence m⟩
#print axioms two_iff
end ForcedGrowth

namespace ForcedGrowth

/-- At a fixed deadline the entire search for two bits reduces to testing
the zero continuation and one candidate for each possible added position. -/
theorem linear_test (n h y : Nat) (lt : y < 2^h) :
    force n h y 2 = true ↔ ¬ SurvivesTo y (h+n) ∧
      ∀ k, h ≤ k → k < h+n → ¬ SurvivesTo (y+2^k) (h+n) := by
  induction n generalizing h with
  | zero => simp [force]; intro _ k lo hi; omega
  | succ n ih =>
    have small := Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) (Nat.le_succ h))
    rw [correct _ _ _ _ lt, fork n h y 1 lt, ← correct _ _ _ _ small,
      ih _ small, one _ _ _ (add_two_pow_mod_and_bits lt).1,
      show h+(n+1) = h+1+n by omega]
    constructor
    · rintro ⟨⟨a,b⟩,c⟩
      refine ⟨a,fun k lo hi => ?_⟩
      by_cases eq : k = h
      · exact eq.symm ▸ c
      · exact b k (by omega) hi
    · rintro ⟨a,b⟩
      exact ⟨⟨a,fun k lo hi => b k (by omega) hi⟩,b h (by omega) (by omega)⟩

/-- Once the zero continuation fails at D, later high bits cannot help.
This upper cutoff does not move when the proposed deadline increases. -/
theorem bounded_test (n h y D : Nat) (lt : y < 2^h)
    (dead : ¬ SurvivesTo y D) (le : D ≤ h+n) :
    force n h y 2 = true ↔
      ∀ k, h ≤ k → k < D → ¬ SurvivesTo (y+2^k) (h+n) := by
  rw [linear_test _ _ _ lt]
  constructor
  · exact fun pair k hk hd => pair.2 k hk (by omega)
  · intro tests
    refine ⟨fun s => dead (survivesTo_mono le s),fun k hk _ hs => ?_⟩
    by_cases early : k < D
    · exact tests k hk early hs
    have lt' := Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) hk)
    have e := (survivesTo_mod_pow2 (y+2^k) k).mpr
      (survivesTo_mono (by omega) hs)
    rw [(add_two_pow_mod_and_bits lt').2.1] at e
    exact dead (survivesTo_mono (by omega) e)
#print axioms bounded_test
end ForcedGrowth
