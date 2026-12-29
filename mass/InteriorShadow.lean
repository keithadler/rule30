import TileSharp
import WaveDeadline
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier Repeat84 MixedClock
namespace CountLift.Header.Interior
open Spatial Barrier
set_option maxHeartbeats 3000000

/-- Altering bits strictly beyond the test preserves its first mismatch,
its decision and the next d observations after the test. -/
theorem same {X Z d : Nat}
    (e : X%2^(departure X+10+d)=Z%2^(departure X+10+d)) :
    departure Z=departure X ∧ (passes Z ↔ passes X) ∧
      jump X%2^(6+d)=jump Z%2^(6+d) := by
  have bit (i : Nat) (l : i≤departure X) : X.testBit i=Z.testBit i := by
    have g := congrArg (fun v : Nat => v.testBit i) e
    simpa only [Nat.testBit_mod_two_pow,decide_eq_true (show i<departure X+10+d by omega),
      Bool.true_and] using g
  have k : departure Z=departure X := by
    apply Nat.le_antisymm
    · apply Nat.le_of_not_gt
      intro a
      apply (scan_spec X _).2.2 (found X)
      change X.testBit (departure X)=_
      rw [bit (departure X) (by omega)]
      exact (scan_spec Z _).2.1 _ a
    apply Nat.le_of_not_gt
    intro a
    apply (scan_spec Z _).2.2 (found Z)
    change Z.testBit (departure Z)=_
    rw [← bit (departure Z) (by omega)]
    exact (scan_spec X _).2.1 _ a
  refine ⟨k,?_,?_⟩
  · have dv := Nat.pow_dvd_pow 2 (show departure X+10≤departure X+10+d by omega)
    have f := congrArg (fun u => u%2^(departure X+10)) e
    simp only [Nat.mod_mod_of_dvd _ dv] at f
    unfold passes
    simp only [k,f]
  unfold jump
  rw [k]
  apply localF
  rw [show 6+d+(departure X+4)=departure X+10+d by omega]
  exact e

theorem window {Y t h Z w d : Nat}
    (size : h+departure (iter F (t+h) Y)+10+d≤w)
    (agree : iter F t Y%2^w=Z%2^w) :
    departure (iter F h Z)=departure (iter F (t+h) Y) ∧
    (passes (iter F h Z) ↔ passes (iter F (t+h) Y)) ∧
    jump (iter F (t+h) Y)%2^(6+d)=jump (iter F h Z)%2^(6+d) := by
  apply same
  rw [iter_F_add] at size ⊢
  apply localF
  have dv := Nat.pow_dvd_pow 2 (show departure (iter F h (iter F t Y))+10+d+h≤w by omega)
  rw [← Nat.mod_mod_of_dvd _ dv,agree,Nat.mod_mod_of_dvd _ dv]

theorem framed {Y c r t h Z d : Nat} (mem : c∈MarkerBand.band)
    (top : Y >>> (r+50)=iterR 50 c) (late : r+49≤14*t)
    (room : 28*h+170+15*d≤2*(r+t))
    (agree : iter F t Y%2^(r+50+t)=Z%2^(r+50+t)) :
    departure (iter F h Z)=departure (iter F (t+h) Y) ∧
    (passes (iter F h Z) ↔ passes (iter F (t+h) Y)) ∧
    jump (iter F (t+h) Y)%2^(6+d)=jump (iter F h Z)%2^(6+d) := by
  have := Pullback.framed (t:=t+h) mem top (by omega)
  exact window (by omega) agree

/-- Rewind a decision at age a by floor((a−41416)/15) ticks. The settled header
and everything above it can be erased before replaying those ticks. -/
def lead (a : Nat) := (a-41416)/15
def replay (Y a : Nat) :=
  let t := a-lead a
  iter F (lead a) (iter F t Y%2^(Y.log2+t-5499))

theorem advance {Y a : Nat} (nz : Y≠0) (late : 41416+Y.log2≤a) :
    departure (replay Y a)=departure (iter F a Y) ∧
    (passes (replay Y a) ↔ passes (iter F a Y)) := by
  have b := Pullback.slope (Y:=Y) (t:=a) nz (by omega)
  let t := a-lead a
  have e : t+lead a=a := by unfold t lead;omega
  let w := Y.log2+t-5499
  have sz : lead a+departure (iter F (t+lead a) Y)+10+0≤w := by
    rw [e];unfold w t lead
    have slack : 30*((a-41416)/15)+82832≤2*a := by omega
    omega
  have g := window (Z:=iter F t Y%2^w) sz (Nat.mod_mod _ _).symm
  rw [e] at g
  exact ⟨g.1,g.2.1⟩
end CountLift.Header.Interior
