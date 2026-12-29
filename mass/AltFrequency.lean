import AltSparse
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier MixedClock
namespace CountLift.Header.AltFilm
open Spatial Barrier
set_option maxHeartbeats 1600000


theorem frequency {Y n : Nat} (nz : Y≠0) (z : readBit Y 0=false)
    (sparse : 2^equalPairs Y 0 n≤2*n)
    (late : 24*2^(12*weight Y 0)*weight Y 0<n) :
    ∃ i, i≤n ∧ ¬Interior.valid (Spatial.orbit Y i) := by
  apply tableFailure nz z
  apply Nat.lt_of_not_ge
  intro h
  apply sizeLimit h _ sparse late
  have := (MixedClock.span Y 0 (n+1)).1
  unfold weight
  omega

#print axioms frequency
end CountLift.Header.AltFilm

namespace CountLift.Header.AltFilm
open Spatial Barrier

/-- A repeat deficit at any later reset detects a failed test from the original seed. -/
theorem window {Y t n : Nat} (nz : Y≠0) (start : readBit Y 0=false)
    (z : readBit Y t=false) (rare : 2^equalPairs Y t n≤2*n)
    (late : 24*2^(12*weight Y t)*weight Y t<n) :
    ∃ i, i≤t/10+n+1 ∧ ¬Interior.valid (Spatial.orbit Y i) := by
  apply Classical.byContradiction
  intro no
  have ok : TenFilm.Good Y (t/10+n+2) := fun i l =>
    Classical.byContradiction (fun bad => no ⟨i,by omega,bad⟩)
  have bound := (MixedClock.span Y t n).2
  have h := necessary (n:=n) nz z (survivesTo_mono (by omega)
    (livePrefix start (by omega) ok))
  apply sizeLimit h _ rare late
  have := (MixedClock.span Y t (n+1)).1
  unfold weight
  omega

#print axioms window
end CountLift.Header.AltFilm
