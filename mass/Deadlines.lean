import Residues
open Ruliology.CellularAutomata
open Rule30ZeroCoastBridge Adjacent
namespace MassFrontier

/-- A finite test. D is fixed to the width and the parent must fail at
the first observation that can detect the inserted bit. -/
def cleared (k H : Nat) : Prop :=
  ∀ x, x < 2^k → SwitchParent x k k → ¬ SurvivesTo (x+2^k) H

private theorem collect (k n : Nat)
    (dies : ∀ x, x < n → SwitchParent x k k → ∃ H, ¬ SurvivesTo (x+2^k) H) :
    ∃ H, ∀ x, x < n → SwitchParent x k k → ¬ SurvivesTo (x+2^k) H := by
  induction n with
  | zero => exact ⟨0,fun _ h => by omega⟩
  | succ n ih =>
    obtain ⟨H,prev⟩ := ih (fun x lt => dies x (by omega))
    by_cases p : SwitchParent n k k
    · obtain ⟨B,endn⟩ := dies n (by omega) p
      refine ⟨max H B,fun x lt par s => ?_⟩
      by_cases e : x=n
      · subst x; exact endn (survivesTo_mono (by omega) s)
      · exact prev x (by omega) par (survivesTo_mono (by omega) s)
    · exact ⟨H,fun x lt par => prev x (by by_cases e : x=n; subst x; contradiction; omega) par⟩

theorem cleared_iff (k : Nat) : (∃ H, cleared k H) ↔ ¬ ForcedAt k := by
  constructor
  · rintro ⟨H,kill⟩ ⟨x,p,perm⟩
    exact kill x p.2.1 p (perm H)
  · intro ban
    apply collect
    intro x _ p
    apply Classical.byContradiction
    intro no
    exact ban ⟨x,p,fun h => Classical.byContradiction (fun dead => no ⟨h,dead⟩)⟩

theorem finite_windows_iff :
    (∀ N, ∃ L H, N ≤ L ∧ ∀ k, L ≤ k → k < L+4 → cleared k H) ↔ MassDiverges := by
  rw [← gap_iff_mass]
  constructor
  · intro windows n
    obtain ⟨l,h,lo,kill⟩ := windows n
    exact ⟨l,lo,fun k a b => (cleared_iff k).mp ⟨h,kill k a b⟩⟩
  · intro gaps n
    obtain ⟨l,lo,ban⟩ := gaps n
    have witness (i : Nat) (hi : i < 4) := (cleared_iff (l+i)).mpr (ban _ (by omega) (by omega))
    obtain ⟨a,ha⟩ := witness 0 (by decide)
    obtain ⟨b,hb⟩ := witness 1 (by decide)
    obtain ⟨c,hc⟩ := witness 2 (by decide)
    obtain ⟨d,hd⟩ := witness 3 (by decide)
    refine ⟨l,max (max a b) (max c d),lo,?_⟩
    intro k p q
    have e : k=l ∨ k=l+1 ∨ k=l+2 ∨ k=l+3 := by omega
    rcases e with rfl|rfl|rfl|rfl
    · exact fun x lt par s => ha x lt par (survivesTo_mono (by omega) s)
    · exact fun x lt par s => hb x lt par (survivesTo_mono (by omega) s)
    · exact fun x lt par s => hc x lt par (survivesTo_mono (by omega) s)
    · exact fun x lt par s => hd x lt par (survivesTo_mono (by omega) s)

theorem finite_residues_iff (r : Nat) :
    (∃ N, ∀ k, N ≤ k → (k%10 = r%10 ∨ k%10 = (r+1)%10) → ∃ H, cleared k H) ↔
      MassDiverges := by
  simp only [cleared_iff]
  exact two_residues_iff r

#print axioms finite_windows_iff
#print axioms finite_residues_iff
end MassFrontier
