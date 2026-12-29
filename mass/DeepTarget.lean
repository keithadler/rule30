import DeepCut
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier MixedClock CountLift.Header.Spatial
namespace DiagonalLedger

theorem afterJump {Y t : Nat} (z : readBit Y 0=false) (pos : 0<t)
    (pair : white (iter F t Y)=true) :
    ∃ j, 10*j<t+9 ∧ ¬passes (orbit Y j) := by
  apply Classical.byContradiction
  intro no
  have ok : ∀ j, j<(t+18)/10 → passes (orbit Y j) :=
    fun j h => Classical.byContradiction (fun e => no ⟨j,by omega,e⟩)
  exact whiteRejects pos pair (survivesTo_mono (by omega) (finitePass z ok))

/-- A single late 00 at the fixed positions suffices. The time can depend
on the seed. The universal premise remains open. -/
theorem viaWhite (test : ∀ Y : Nat, Y%64=22 → 2^20≤Y%2^47 →
    ∃ t, 0<t ∧ white (iter F t Y)=true) : MassDiverges := by
  apply orbit_mass_iff.mpr
  intro Y z
  by_cases small : Y%2^47<2^20
  · obtain ⟨i,_,bad⟩ := cut small z
    exact ⟨i,bad⟩
  by_cases p : passes Y
  · obtain ⟨t,pos,pair⟩ := test Y (lowSix p) (by omega)
    obtain ⟨i,_,bad⟩ := afterJump z pos pair
    exact ⟨i,bad⟩
  exact ⟨0,p⟩

#print axioms afterJump
#print axioms viaWhite
end DiagonalLedger
