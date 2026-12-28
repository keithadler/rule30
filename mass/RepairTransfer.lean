import TwoBits
open Ruliology.CellularAutomata.Rule30ZeroCoastBridge
namespace ForcedGrowth

/-- A separate deadline for each possible extra bit. Only the first
failure of y matters. No rate or common cutoff is part of the premise. -/
def RepairTransfer (m : Nat) : Prop :=
  ∀ y D : Nat, m ≤ popcount y → SurvivesTo y (width y) →
    SurvivesTo y D → ¬ SurvivesTo y (D+1) →
    ∀ k, width y ≤ k → k ≤ D → SurvivesTo (y+2^k) (k+1) →
      ∃ B, ¬ SurvivesTo (y+2^k) B

theorem first_failure {y H : Nat} (start : SurvivesTo y 0) (dead : ¬ SurvivesTo y H) :
    ∃ D, D < H ∧ SurvivesTo y D ∧ ¬ SurvivesTo y (D+1) := by
  induction H with
  | zero => contradiction
  | succ n ih =>
    by_cases alive : SurvivesTo y n
    · exact ⟨n,by omega,alive,dead⟩
    · obtain ⟨D,h,a,b⟩ := ih alive
      exact ⟨D,by omega,a,b⟩

/-- Combine finitely many potentially different deadlines. -/
theorem common (y h D : Nat)
    (fin : ∀ k, h ≤ k → k < D → ∃ B, ¬ SurvivesTo (y+2^k) B) :
    ∃ H, D ≤ H ∧ ∀ k, h ≤ k → k < D → ¬ SurvivesTo (y+2^k) H := by
  induction D with
  | zero => exact ⟨0,by omega,fun k _ bad => by omega⟩
  | succ d ih =>
    obtain ⟨H,le,all⟩ := ih (fun k lo hi => fin k lo (by omega))
    by_cases small : d < h
    · exact ⟨d+1,by omega,fun k lo hi => by omega⟩
    obtain ⟨B,ban⟩ := fin d (by omega) (by omega)
    refine ⟨max (H+1) B,by omega,?_⟩
    intro k lo hi hs
    by_cases eq : k = d
    · subst k; exact ban (survivesTo_mono (by omega) hs)
    · exact all k lo (by omega) (survivesTo_mono (by omega) hs)

theorem transfer_iff_two (m : Nat) : RepairTransfer m ↔ TwoBits m := by
  constructor
  · intro trans y expensive ok known
    obtain ⟨b,hb⟩ := known
    obtain ⟨D,_,live,dead⟩ := first_failure (by rfl) hb
    have fin : ∀ k, width y ≤ k → k < D+1 → ∃ B, ¬ SurvivesTo (y+2^k) B := by
      intro k lo hi
      by_cases a : SurvivesTo (y+2^k) (k+1)
      · exact trans y D expensive ok live dead k lo (by omega) a
      · exact ⟨_,a⟩
    obtain ⟨H,le,ban⟩ := common y (width y) (D+1) fin
    refine ⟨H,(bounded_test H _ _ (D+1) (width_lt y) dead (by omega)).mpr ?_⟩
    exact fun k lo hi hs => ban k lo hi (survivesTo_mono (by omega) hs)
  · intro two y D expensive ok _ dead k lo _ _
    obtain ⟨n,c⟩ := two y expensive ok ⟨_,dead⟩
    have lt := Nat.lt_of_lt_of_le (width_lt y) (Nat.pow_le_pow_right (by decide) lo)
    exact ⟨_,singleton_fails c k lt⟩

#print axioms transfer_iff_two
end ForcedGrowth
