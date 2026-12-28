import GapExpansion
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier
namespace MixedClock

/-- Each entry specifies how many extra copies follow the first. -/
def schedule (a b : Word) (extra : Nat → Nat) : Nat → Word
  | 0 => a
  | 1 => b
  | n+2 => copies (schedule a b extra (n+1)) (extra n+1) ++ schedule a b extra n

theorem legal {a b : Word} (ha : Blocks a) (hb : Blocks b)
    (extra : Nat → Nat) (n : Nat) : Blocks (schedule a b extra n) := by
  have many {w : Word} (hw : Blocks w) (k : Nat) : Blocks (copies w k) := by
    induction k with
    | zero => exact .empty
    | succ k ih => exact Odd80.combine hw ih
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact ha
    | 1 => exact hb
    | n+2 =>
      rw [schedule]
      exact Odd80.combine (many (ih (n+1) (by omega)) _) (ih n (by omega))

theorem directive {a b : Word} (ha : 0<a.length) (hb : 0<b.length)
    (extra : Nat → Nat) : Expansion (schedule a b extra) :=
  ⟨ha,hb,fun n => ⟨extra n,by rw [schedule]⟩⟩

/-- A mismatch with a positive-index stage, which is also a prefix of
all subsequent stages. The bound is independent of the extra counts. -/
theorem mixed_deadline {a b : Word} (ha : 0<a.length) (hb : 0<b.length)
    (extra : Nat → Nat) {y : Nat} (nz : y≠0) (t : Nat) :
    ∃ m i : Nat, 1≤m ∧ i<62*max (y.log2+t) (max a.length b.length) ∧
      ∃ hi : i<(schedule a b extra m).length,
        readBit y (t+i) ≠ (schedule a b extra m)[i] := by
  apply Classical.byContradiction
  intro none
  apply expansion_bound (directive ha hb extra) nz
    (show y.log2+t≤max (y.log2+t) (max a.length b.length) by omega)
    (show a.length≤_ by omega) (show b.length≤_ by omega)
  intro m pos u pre le
  unfold Seen
  apply List.ext_getElem
  · rw [trace_length]
  intro i _ hi
  obtain ⟨v,e⟩ := pre
  have small : i<(schedule a b extra m).length := by rw [e,List.length_append]; omega
  have same : readBit y (t+i)=(schedule a b extra m)[i] :=
    Classical.byContradiction (fun ne => none ⟨m,i,pos,by omega,small,ne⟩)
  simp only [e] at same
  rw [List.getElem_append_left hi] at same
  rw [trace_getElem _ _ _ hi]
  exact (reading _ _ _).trans same
#print axioms legal
#print axioms mixed_deadline
end MixedClock
