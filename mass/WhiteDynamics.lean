import DeepWitness
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
namespace DiagonalLedger

def col (X j t : Nat) := (iter F t X).testBit j
def clear (X t : Nat) := white (iter F t X)=false

theorem adjacent {X t : Nat} (ok : clear X t) :
    col X 9 t= !(col X 8 t && col X 8 (t+1)) ∧
    (col X 8 t=false → col X 8 (t+1)= !(col X 7 t)) := by
  unfold clear white at ok
  unfold col
  rw [iter,F_testBit]
  simp only [show 8+1=9 by rfl,show 8-1=7 by rfl,ite_eq_right (by decide : (8:Nat)≠0)]
  cases e : (iter F t X).testBit 8 <;> cases f : (iter F t X).testBit 9 <;>
    cases g : (iter F t X).testBit 7 <;> simp [e,f] at ok ⊢

theorem ahead {X t : Nat} (ok : clear X t) (later : clear X (t+1)) :
    col X 10 t=(col X 8 (t+1) && col X 8 (t+2)) := by
  have a := (adjacent later).1
  have b : (col X 9 t || col X 8 t)=true := by
    unfold clear white at ok
    unfold col
    rw [Bool.or_comm]; cases e : ((iter F t X).testBit 8 || (iter F t X).testBit 9) <;> simp [e] at ok ⊢
  have e : col X 9 (t+1)=xor (col X 10 t) (col X 9 t || col X 8 t) := by
    unfold col
    rw [iter,F_testBit];rfl
  rw [e,b] at a
  simpa using a

theorem uncovered {X t : Nat} (miss : col X 10 t≠(col X 8 (t+1) && col X 8 (t+2))) :
    white (iter F t X)=true ∨ white (iter F (t+1) X)=true := by
  cases p : white (iter F t X) with
  | true => exact .inl rfl
  | false =>
    cases q : white (iter F (t+1) X) with
    | true => exact .inr rfl
    | false => exact False.elim (miss (ahead p q))

/-- An isolated one in the ninth bit (zero based) forces a simultaneous
white pair at one of the same three times. -/
theorem isolated {X t : Nat} (p : col X 9 t=false)
    (q : col X 9 (t+1)=true) (r : col X 9 (t+2)=false) :
    ∃ j, j≤2 ∧ white (iter F (t+j) X)=true := by
  apply Classical.byContradiction
  intro no
  have ok (i : Nat) (l : i≤2) : clear X (t+i) := by
    unfold clear
    cases e : white (iter F (t+i) X) with
    | false => rfl
    | true => exact False.elim (no ⟨i,l,e⟩)
  have a := (adjacent (ok 0 (by decide))).1
  have b := (adjacent (ok 1 (by decide))).1
  have c := (adjacent (ok 2 (by decide))).1
  rw [Nat.add_zero,p] at a
  rw [q] at b
  rw [r] at c
  simp at a c
  rw [a.2,c.1] at b
  contradiction

#print axioms ahead
#print axioms uncovered
#print axioms isolated
end DiagonalLedger
