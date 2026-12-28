import GapForecast
import HeaderStop
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier MixedClock GapBalance
namespace GapDrift

variable {Y c r n v t p m : Nat}

/-- A successful scan must pass both tests, including at resets between tens. -/
theorem screen (mem : c∈MarkerBand.band) (top : Y >>> (r+50)=iterR 50 c)
    (low : Y%2^102=CountLift.Header.Deep.code) (pos : 0<n)
    (ok : CountLift.Header.Spatial.walk Y r 96 n=some v) (z : readBit Y t=false) (hp : 0<p) :
    (bound (r+67) t p m ≤ v → ∀ model : Model Y t p,
      ∃ i, atGap Y t i≤bound (r+67) t p m ∧ m≤count (mistake model) 0 i) ∧
    (deadline (r+67) t p m ≤ v+1 →
      ∃ i, atGap Y t (i+p)<deadline (r+67) t p m ∧
      m≤up (tens Y t) p i ∧ m≤down (tens Y t) p i) := by
  have chain := (CountLift.Header.Spatial.walk_iff mem top).mp ok
  have live := CountLift.Header.Spatial.accepted (CountLift.Header.Spatial.ninePrefix low) chain pos
  exact ⟨fun h model => errors model (header mem top) z (survivesTo_mono (by omega) live),
    fun h => oscillation (header mem top) z hp (survivesTo_mono h live)⟩

def cyclic (Y t : Nat) (hp : 0<p) (pattern : Nat → Nat) : Model Y t p where
  state i := i%p
  guess := pattern
  next i := (i+1)%p
  small i := Nat.mod_lt i hp
  update i _ := by simp [Nat.mod_add_mod]

theorem distance (hp : 0<p) (pattern : Nat → Nat) {k : Nat} (sep : Separated Y k)
    (z : readBit Y t=false) (live : SurvivesTo Y (bound k t p m+1)) :
    ∃ i, atGap Y t i≤bound k t p m ∧
      m≤count (fun j => if pattern (j%p)=gap Y (atGap Y t j) then 0 else 1) 0 i :=
  errors (cyclic Y t hp pattern) sep z live

#print axioms screen
#print axioms distance
end GapDrift
