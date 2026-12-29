import Ruliology.CellularAutomata.Rule30PeriodicThreeFive
import BurstFailure
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier MixedClock Rule30PeriodicThreeFive
namespace CountLift.Header.AltFilm
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def Pattern (Y n : Nat) := ∀ j, j<n → readBit Y j=boundary j
def cell (i t : Nat) := row t i

theorem law (i t : Nat) :
    cell (i+2) t=xor (cell (i+1) (t+1)) (cell i t || cell (i+1) t) := by
  unfold cell
  rw [row_step,Bool.or_comm]

theorem carrierAt {Y k i : Nat} (h : Pattern Y k) (hi : i<k) (lo : 39≤i) :
    Y.testBit i=cell (i+286) 0 := by
  change Rule30ZeroBoundary.zrow (rowOfNat Y) 0 (i+1)=_
  rw [Rule30ZeroBoundary.history_eq_recon]
  have a : ∀ j, j<i+1 → Rule30ZeroBoundary.zrow (rowOfNat Y) (0+j) 1=boundary (0+j) := by
    intro j l
    rw [Nat.zero_add,zrow_rowOfNat_col1]
    exact h _ (by omega)
  rw [Rule30ZeroBoundary.recon_local _ _ a,recon_full,fullRow,ite_eq_right (by omega : ¬i+1<40),
      show i+1+285=i+286 by omega]
  rfl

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
end CountLift.Header.AltFilm
