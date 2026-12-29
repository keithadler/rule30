import Ruliology.CellularAutomata.Rule30NineTenthsRing
import WavePullback
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier MixedClock Rule30NineTenthsRing
namespace CountLift.Header.TenFilm
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/-- Shift the PrizeKit film so the reset occurs at phase zero. -/
def cell (i t : Nat) := column i (t+9)
def Ten (Y n : Nat) := ∀ j, j<n → readBit Y j=decide (j%10≠0)

theorem origin (t : Nat) : cell 0 t = decide (t%10≠0) ∧
    cell 1 t=xor (cell 0 (t+1)) (cell 0 t) := by
  have c : ∀ s : Fin 10, cell 0 s.val=decide (s.val%10≠0) ∧
      cell 1 s.val=xor (cell 0 (s.val+1)) (cell 0 s.val) := by decide +kernel
  simpa only [cell,column,Nat.mod_mod,Nat.add_assoc,Nat.mod_add_mod] using c ⟨t%10,by omega⟩

theorem law (i t : Nat) :
    cell (i+2) t=xor (cell (i+1) (t+1)) (cell i t || cell (i+1) t) := by
  have c : ∀ j : Fin 155, ∀ s : Fin 10,
      cell (j.val+2) s.val=xor (cell (j.val+1) (s.val+1)) (cell j.val s.val || cell (j.val+1) s.val) :=
    by decide +kernel
  simpa only [cell,column,Nat.mod_mod,Nat.add_assoc,Nat.mod_add_mod] using c ⟨i%155,by omega⟩ ⟨t%10,by omega⟩

theorem triangle {Y n : Nat} (h : Ten Y n) (i t : Nat) (lt : i+t<n) :
    (iter F t Y).testBit i=cell i t := by
  induction i using Nat.strongRecOn generalizing t with
  | ind i ih =>
    match i with
    | 0 => exact (h _ (by omega)).trans (origin t).1.symm
    | 1 =>
      have a := ih 0 (by omega) t (by omega)
      have b := ih 0 (by omega) (t+1) (by omega)
      rw [iter,F_testBit,ite_eq_left rfl,Bool.or_false] at b
      rw [(origin t).2,← b,← a]
      cases (iter F t Y).testBit 0 <;> cases (iter F t Y).testBit 1 <;> rfl
    | j+2 =>
      rw [Pullback.inverse _ (j+1) (by omega),← show iter F (t+1) Y=F (iter F t Y) by rfl,
        ih (j+1) (by omega) (t+1) (by omega),show j+1-1=j by omega,
        ih j (by omega) t (by omega),ih (j+1) (by omega) t (by omega),law]

def Match (X a p t b : Nat) := ∀ i, a+i<b → X.testBit (a+i)=cell (p+i) t

def pull (p t : Nat) (a b : Bool) : Nat → Bool × Bool
  | 0 => (a,b)
  | i+1 =>
    let u := pull p t a b i
    (u.2,xor (cell (p+i) t) (u.1 || u.2))

def Sync (p t s : Nat) := ∀ a b, pull p (t+1) a b (s+1)=(cell (p+s) t,cell (p+s+1) t)
instance (p t s : Nat) : Decidable (Sync p t s) := by unfold Sync;infer_instance

theorem back {X a p t b s : Nat} (pos : 0<a) (sync : Sync p t s)
    (h : Match (F X) a p (t+1) b) : Match X (a+s) (p+s) t (b+1) := by
  have recover (j : Nat) (lim : a+j≤b) :
      pull p (t+1) (X.testBit (a-1)) (X.testBit a) j=(X.testBit (a+j-1),X.testBit (a+j)) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pull,ih (by omega),← h j (by omega),← Pullback.inverse _ _ (by omega),
        show a+(j+1)-1=a+j by omega,Nat.add_assoc]
  intro i hi
  induction i using Nat.strongRecOn with
  | ind i ih =>
    match i with
    | 0 =>
      have g := congrArg Prod.fst (sync (X.testBit (a-1)) (X.testBit a))
      rw [pull] at g
      exact (congrArg Prod.snd (recover s (by omega))).symm.trans g
    | 1 =>
      have g := congrArg Prod.snd ((recover (s+1) (by omega)).symm.trans (sync _ _))
      simpa only [Nat.add_assoc] using g
    | j+2 =>
      rw [← Nat.add_assoc,Pullback.inverse _ _ (by omega),show a+s+j+1-1=a+s+j by omega,
        ih j (by omega) (by omega),Nat.add_assoc (a+s) j 1,ih (j+1) (by omega) (by omega),
        Nat.add_assoc a s (j+1),h _ (by omega)]
      simpa only [Nat.add_assoc] using (law (p+s+j) t).symm

#print axioms back
end CountLift.Header.TenFilm
