import DeepHoles
import DeepFailure
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier MixedClock CountLift.Header.Spatial
namespace DiagonalLedger
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def white (Y : Nat) := !(Y.testBit 8 || Y.testBit 9)
def hit (Y : Nat) : Nat → Bool
  | 0 => false
  | n+1 => white Y || hit (F Y) n

theorem hit_iff (Y n : Nat) :
    hit Y n=true ↔ ∃ t, t<n ∧ white (iter F t Y)=true := by
  induction n generalizing Y with
  | zero => simp [hit]
  | succ n ih =>
    rw [hit,Bool.or_eq_true,ih]
    constructor
    · rintro (e|⟨t,l,h⟩)
      · exact ⟨0,by omega,e⟩
      exact ⟨t+1,by omega,by rw [Nat.add_comm,iter_F_add];exact h⟩
    rintro ⟨_|t,l,h⟩
    · exact .inl h
    rw [Nat.add_comm,iter_F_add] at h
    exact .inr ⟨t,by omega,h⟩

theorem whiteRejects {Y t : Nat} (pos : 0<t) (whitePair : white (iter F t Y)=true) :
    ¬SurvivesTo Y (t+10) := by
  intro live
  have g := flux (m:=t+8) live (by omega) (by omega)
  unfold D carry at g
  simp only [D,Nat.add_sub_cancel,show t+8+1-9=t by omega,show 9-1=8 by decide,
    ite_eq_left (by omega : 9≤t+8+1),ite_eq_left (by omega : 8≤t+8),
    ite_eq_right (by decide : (9:Nat)≠0)] at g
  simp [white] at whitePair
  simp [whitePair.1,whitePair.2,b] at g

def startTime (Y : Nat) := max 12 (Y.log2+2)-8
def search (Y n : Nat) := hit (iter F (startTime Y) Y) n

theorem searchRejects {Y n : Nat} (ok : search Y n=true) :
    ¬SurvivesTo Y (startTime Y+n+9) := by
  obtain ⟨t,l,h⟩ := (hit_iff _ _).mp ok
  rw [←iter_F_add] at h
  exact fun s => whiteRejects (by unfold startTime;omega) h (survivesTo_mono (by omega) s)

theorem sharp : search 7382 24=false ∧ search 7382 25=true ∧
    search 321110 24=false ∧ search 321110 25=true := by decide +kernel

#print axioms searchRejects
#print axioms sharp
end DiagonalLedger
