import EarlyMixed
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Frame80 MassFrontier HeadBand
namespace MixedClock

/-- Across three consecutive gaps, exactly one neighboring pair is equal. -/
def Triple (y t : Nat) : Prop :=
  ∃ same, PairAt y t same ∧ PairAt y (t+gap y t) (!same)

theorem transition {y t j : Nat} {same : Bool} (live : SurvivesTo y (j+11))
    (lo : t≤j) (a : PairAt y t same) (b : PairAt y j (!same)) :
    ∃ u, t≤u ∧ u<j ∧ Triple y u := by
  suffices aux : ∀ n t, j=t+n → PairAt y t same → ∃ u, t≤u ∧ u<j ∧ Triple y u from
    aux (j-t) t (by omega) a
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro v eq p
    have lt : v<j := by
      by_cases e : v=j
      · subst v
        have h := p.2.symm.trans b.2
        cases same <;> contradiction
      omega
    have g : gap y v=6 ∨ gap y v=10 := by unfold gap; split <;> simp
    have le : v+gap y v≤j := by
      apply Classical.byContradiction
      intro bad
      have h := gap_spec (survivesTo_mono (by omega) live) p.1 (j-v) (by omega)
      rw [show v+(j-v)=j by omega,b.1,decide_eq_true (by omega : 0<j-v ∧ j-v<gap y v)] at h
      contradiction
    have r := reset (survivesTo_mono (by omega) live) p.1
    by_cases f : PairAt y (v+gap y v) same
    · obtain ⟨u,l,h,tr⟩ := ih (j-(v+gap y v)) (by omega) (v+gap y v) (by omega) f
      exact ⟨u,by omega,h,tr⟩
    exact ⟨v,Nat.le_refl _,lt,same,p,r,by
      unfold PairAt at f
      cases same <;> simp [r] at f ⊢ <;> exact f⟩

theorem triple_window {k h y : Nat} (wide : 257≤k) (head : h∈reps)
    (row : PhaseStep.Row k h y) (s : Nat) (live : SurvivesTo y (k+2*s-52)) :
    ∃ u, s≤u ∧ u<k+2*s-63 ∧ Triple y u := by
  obtain ⟨t,l,r,z⟩ := nearby s (survivesTo_mono (by omega) live)
  have mem : y >>> (k-99) ∈ s100 := by
    rw [row.2.2.2.2]
    have sub : reps.all (fun v => decide (v ∈ s100)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp sub _ head)
  let same := decide (gap y (t+gap y t) = gap y t)
  obtain ⟨j,lo,hi,b⟩ := early mem (by omega) (survivesTo_mono (by omega) live) z (!same)
  obtain ⟨u,e,f,g⟩ := transition (same:=same) (survivesTo_mono (by omega) live) lo ⟨z,rfl⟩ b
  exact ⟨u,by omega,by omega,g⟩
#print axioms triple_window
end MixedClock
