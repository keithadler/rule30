import HeaderBarrier
import GapOrbit
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Endpoint Repeat84 MixedClock
namespace CountLift.Header.Barrier
open Spatial

/-- Two successful signature tests force at least twenty observations
past the first mismatch. -/
theorem joint {X : Nat} (p : passes X) (next : passes (jump X)) :
    SurvivesTo X (departure X+20) := by
  obtain ⟨pre,z⟩ := bridge p
  have s := (pass_iff z).mp next
  have l : 6≤departure (jump X) := next.1
  have a := survivesTo_mono (show 16≤_ by omega) s
  rw [show departure X+20=departure X+4+16 by omega]
  unfold SurvivesTo
  rw [trace_add]
  exact (OddDescent.glue _ pre (trace (jump X) 16) a (by simp [trace])).1

theorem shortPair (cycles : AllCycles) {X q : Nat} (big : 84≤q)
    (head : X >>> q∈MarkerBand.band) (p : passes X) (next : passes (jump X)) :
    departure X<q := by
  apply Nat.lt_of_not_ge
  intro le
  have a := (agrees X _).mp (scan_spec X (84*(X.log2+1)+2)).2.1
  apply deadline cycles big head (fun i h => a i (Nat.lt_of_lt_of_le h le))
  exact survivesTo_mono (by omega) (joint p next)

def age (Y : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => age Y n + (departure (Spatial.orbit Y n)+4)

theorem succOrbit (Y n : Nat) : Spatial.orbit Y (n+1)=jump (Spatial.orbit Y n) := by
  induction n generalizing Y with
  | zero => rfl
  | succ n ih => specialize ih (jump Y); simp only [Spatial.orbit] at ih ⊢; exact ih

theorem evolve (Y n : Nat) : Spatial.orbit Y n=iter F (age Y n) Y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [succOrbit,age,iter_F_add,← ih]
    rfl

theorem elapsed {Y n : Nat} (ok : ∀ i, i<n → passes (Spatial.orbit Y i)) :
    10*n≤age Y n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have l := ih (fun i h => ok i (by omega))
    have := (ok n (by omega)).1
    rw [age];omega

theorem mature (cycles : AllCycles) {Y n : Nat} (nz : Y≠0) (late : 2494≤n)
    (ok : ∀ i, i≤n+1 → passes (Spatial.orbit Y i)) :
    departure (Spatial.orbit Y n)+5500≤Y.log2+age Y n := by
  have e := elapsed (Y:=Y) (n:=n) (fun i h => ok i (by omega))
  let q := Y.log2+age Y n-5499
  have h : Spatial.orbit Y n >>> q∈MarkerBand.band := by
    rw [evolve]
    exact MarkerBand.ready.2 Y nz _ _ (by omega) (by unfold q;omega)
  have a := shortPair cycles (by unfold q;omega) h (ok n (by omega))
    (by rw [← succOrbit];exact ok _ (by omega))
  unfold q at a;omega

#print axioms joint
end CountLift.Header.Barrier
