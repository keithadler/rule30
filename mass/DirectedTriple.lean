import CombinedFrontier
import MixedTriple
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Frame80 MassFrontier
namespace MixedClock

def advance (y t : Nat) := t + gap y t

/-- The first and third gaps are prescribed. The middle gap is unrestricted. -/
def Directed (y t a b : Nat) : Prop :=
  readBit y t = false ∧ gap y t = a ∧ gap y (advance y (advance y t)) = b

private def score (y t a : Nat) :=
  (if gap y t = a then 1 else 0 : Nat) + (if gap y (advance y t) = a then 1 else 0)

private theorem values (y t : Nat) : gap y t=6 ∨ gap y t=10 := by
  unfold gap; split <;> simp

private theorem change {y t : Nat} (h : Triple y t) :
    gap y t ≠ gap y (advance y (advance y t)) := by
  obtain ⟨s,p,q⟩ := h
  intro e
  have a : decide (gap y (advance y t) = gap y t) = s := p.2
  have b : decide (gap y (advance y (advance y t)) = gap y (advance y t)) = !s := q.2
  rw [← e] at b
  cases s <;> simp at a b <;> omega

private theorem increase {y t a b : Nat} (ab : (a=6 ∧ b=10) ∨ (a=10 ∧ b=6))
    (r : readBit y t=false) (no : ¬Directed y t a b) :
    score y t a ≤ score y (advance y t) a ∧
    (Triple y t → score y t a < score y (advance y t) a) := by
  have f := values y t
  have g := values y (advance y (advance y t))
  unfold Directed at no
  have ban : gap y t=a → gap y (advance y (advance y t)) ≠ b := fun x z => no ⟨r,x,z⟩
  unfold score
  constructor
  · split <;> split <;> split <;> omega
  · intro h
    have n := change h
    split <;> split <;> split <;> omega

private theorem cross {y t j a b : Nat} (ab : (a=6 ∧ b=10) ∨ (a=10 ∧ b=6))
    (live : SurvivesTo y (j+11)) (lt : t<j) (tr : Triple y t) (endpt : readBit y j=false)
    (no : ∀ v, t≤v → v<j → ¬Directed y v a b) :
    score y t a < score y j a := by
  have walk (v : Nat) (_l : t≤v) (h : v<j) (r : readBit y v=false) :
      v < advance y v ∧ advance y v ≤ j ∧ readBit y (advance y v)=false := by
    have ok : SurvivesTo y (v+11) := survivesTo_mono (by omega) live
    have g := values y v
    unfold advance
    refine ⟨by omega,?_,reset ok r⟩
    apply Classical.byContradiction
    intro bad
    have e := gap_spec ok r (j-v) (by omega)
    rw [show v+(j-v)=j by omega,endpt,decide_eq_true (by omega : 0<j-v ∧ j-v<gap y v)] at e
    contradiction
  have mono (n v : Nat) (eq : j=v+n) (l : t≤v) (r : readBit y v=false) :
      score y v a ≤ score y j a := by
    induction n using Nat.strongRecOn generalizing v with
    | ind n ih =>
      by_cases e : v=j
      · rw [e]; exact Nat.le_refl _
      have h : v<j := by omega
      obtain ⟨u,w,z⟩ := walk v l h r
      exact Nat.le_trans (increase ab r (no v l h)).1
        (ih (j-advance y v) (by omega) (advance y v) (by omega) (by omega) z)
  have r : readBit y t=false := by obtain ⟨_,p,_⟩ := tr; exact p.1
  obtain ⟨u,w,z⟩ := walk t (by omega) lt r
  exact Nat.lt_of_lt_of_le ((increase ab r (no t (by omega) lt)).2 tr)
    (mono (j-advance y t) (advance y t) (by omega) (by omega) z)

private theorem starts {y t : Nat} (a : Triple y t) : readBit y t=false := by
  obtain ⟨_,h,_⟩ := a
  exact h.1

/-- Three disjoint triple windows force each direction of change
between the first and third gap. The middle gap is unrestricted. -/
theorem directed_window {k h y : Nat} (wide : 257≤k) (head : h∈reps)
    (row : PhaseStep.Row k h y) (s : Nat) (live : SurvivesTo y (7*k+8*s-430))
    {a b : Nat} (ab : (a=6 ∧ b=10) ∨ (a=10 ∧ b=6)) :
    ∃ u, s≤u ∧ u<7*k+8*s-441 ∧ Directed y u a b := by
  obtain ⟨u,l,r,x⟩ := triple_window wide head row s (survivesTo_mono (by omega) live)
  obtain ⟨v,i,j,z⟩ := triple_window wide head row (k+2*s-63) (survivesTo_mono (by omega) live)
  obtain ⟨w,m,n,p⟩ := triple_window wide head row (3*k+4*s-189) (survivesTo_mono (by omega) live)
  apply Classical.byContradiction
  intro bad
  have no (t : Nat) (lo : s≤t) (hi : t<7*k+8*s-441) : ¬Directed y t a b :=
    fun d => bad ⟨t,lo,hi,d⟩
  have f := cross ab (survivesTo_mono (by omega : v+11 ≤ _) live) (by omega) x (starts z)
    (fun t lt ht => no t (by omega) (by omega))
  have g := cross ab (survivesTo_mono (by omega : w+11 ≤ _) live) (by omega) z (starts p)
    (fun t lt ht => no t (by omega) (by omega))
  have q := (increase ab (starts p) (no w (by omega) (by omega))).2 p
  have cap : score y (advance y w) a ≤ 2 := by
    unfold score
    split <;> split <;> omega
  omega

theorem both_directions {k h y : Nat} (wide : 257≤k) (head : h∈reps)
    (row : PhaseStep.Row k h y) (s : Nat) (live : SurvivesTo y (7*k+8*s-430)) :
    (∃ u, s≤u ∧ u<7*k+8*s-441 ∧ Directed y u 6 10) ∧
    (∃ v, s≤v ∧ v<7*k+8*s-441 ∧ Directed y v 10 6) :=
  ⟨directed_window wide head row s live (by decide),
    directed_window wide head row s live (by decide)⟩

#print axioms both_directions
end MixedClock

namespace Frame80
open MixedClock Adjacent

theorem directed_failure : ¬MassDiverges ↔
    ∃ k h y, 257≤k ∧ h∈reps ∧ Residual k h y ∧ ResetConditions k y ∧
      (∀ s, (∃ u, s≤u ∧ u<7*k+8*s-441 ∧ Directed y u 6 10) ∧
            (∃ v, s≤v ∧ v<7*k+8*s-441 ∧ Directed y v 10 6)) ∧ Immortal y := by
  rw [combined_failure]
  constructor
  · rintro ⟨k,h,y,wide,head,res,cond,live⟩
    exact ⟨k,h,y,wide,head,res,cond,fun s => both_directions wide head res.1 s (live _),live⟩
  · rintro ⟨k,h,y,wide,head,res,cond,_,live⟩
    exact ⟨k,h,y,wide,head,res,cond,live⟩
#print axioms directed_failure
end Frame80
