import DoublingTens
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier MixedClock
namespace CountLift.Header.TenFilm
open Spatial Barrier Interior.Code
set_option maxHeartbeats 3000000

/-- Intervening words can grow proportionally to the block of tens. -/
def FitsBetween (f : Nat → List Nat) := ∀ j, size (f j)≤2*2^j+6

theorem elapsedBound (xs : List Nat) {f : Nat → List Nat} (fit : FitsBetween f) (j : Nat) :
    size (stages xs f j)+12≤size xs+12*2^j := by
  induction j with
  | zero => simp [stages]
  | succ j ih =>
    rw [stages,Nat.pow_succ]
    have a := concatSize (stages xs f j) (List.replicate (2^j) 0 ++ f j)
    have b := concatSize (List.replicate (2^j) 0) (f j)
    rw [zeroSize] at b
    have := fit j
    omega

theorem mixedDeadline {X j : Nat} {xs : List Nat} {f : Nat → List Nat}
    (fit : FitsBetween f) (wide : 3*X.log2+400≤2^j) (past : 2*size xs≤2^j) :
    ¬run X (stages xs f (j+1)) := by
  intro ok
  rw [stages,← List.append_assoc] at ok
  have r := trim ok
  have h := zerosTen _ _ (afterPrefix _ _ _ r)
  rw [evolve] at h
  have a := stretch (Interior.Code.start (trim r)).2 h
  have b := sizeAge (trim r)
  have c := elapsedBound xs fit j
  unfold weight at a
  omega

theorem mixedFailure (X : Nat) (xs : List Nat) {f : Nat → List Nat}
    (fit : FitsBetween f) : ¬∀ j, run X (stages xs f j) := by
  intro all
  let j := 3*X.log2+400+2*size xs
  have h : j<2^j := Nat.lt_two_pow_self
  exact mixedDeadline fit (j:=j) (by omega) (by omega) (all _)

/-- One free choice of one, two or three sixes before each intervening ten. -/
def rich (f : Nat → List Nat) := ∀ j,
  (f j).length=2^j/16 ∧ ∀ a∈f j, 1≤a ∧ a≤3

theorem richFits {f : Nat → List Nat} (h : rich f) : FitsBetween f := by
  intro j
  have b (ys : List Nat) (pos : ∀ a∈ys, 1≤a ∧ a≤3) :
      size ys≤28*ys.length+6 := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons a ys ih =>
      have := pos a (by simp)
      specialize ih (fun x hx => pos x (by simp [hx]))
      rw [size,List.length_cons];omega
  have a := b _ (h j).2
  rw [(h j).1] at a
  omega

theorem denseChanges {f : Nat → List Nat} (h : rich f) (xs : List Nat) (j : Nat) :
    2^j/16≤bursts (stages xs f (j+1)) := by
  have same : (f j).filter (fun a => decide (0<a))=f j := by
    apply List.filter_eq_self.mpr
    intro a ha
    exact decide_eq_true ((h j).2 a ha).1
  have e : bursts (f j)=2^j/16 := by rw [bursts,same,(h j).1]
  rw [stages,addBursts,addBursts,e];omega

theorem manyTens (f : Nat → List Nat) (xs : List Nat) (j : Nat) :
    2^j≤(stages xs f (j+1)).length := by
  rw [stages,List.length_append,List.length_append,List.length_replicate]
  omega

theorem richExample (g : Nat → Nat → Nat) :
    rich (fun j => (List.range (2^j/16)).map (fun i => 1+g j i%3)) := by
  intro j
  refine ⟨by simp,?_⟩
  intro a ha
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  omega

#print axioms mixedDeadline
#print axioms mixedFailure
#print axioms richFits
#print axioms denseChanges
#print axioms manyTens
#print axioms richExample
end CountLift.Header.TenFilm
