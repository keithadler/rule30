import AltDiagonal
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier MixedClock DiagonalLedger
namespace CountLift.Header.AltFilm
set_option maxHeartbeats 2000000

def ticks (Y a n : Nat) := atGap Y a (n+1)-a

theorem observe {Y a n : Nat} (z : readBit Y a=false)
    (live : SurvivesTo Y (a+ticks Y a n+11)) :
    8*ones Y a (ticks Y a n)+2*doubles 6 Y a n+2*ends Y a n=
    7*ticks Y a n+2*doubles 10 Y a n+2 := by
  unfold ticks at *
  have l := (MixedClock.span Y a (n+1)).1
  rw [Nat.add_sub_of_le (by omega)] at live
  have := exactOnes z live
  have := (totals (Y:=Y) (a:=a) n).2
  omega

def thresholdAt (Y a n i : Nat) :=
  let t := ticks Y a n
  let w := width Y a t
  80*bonds Y a i w+11*t+10*doubles 10 Y a n+10+80*mass Y a w ≤
  40*newCells Y a i w+24*(Y.log2+a)+160+10*doubles 6 Y a n+10*ends Y a n

theorem required {Y a n : Nat} (nz : Y≠0) (late : Y.log2+1<a)
    (z : readBit Y a=false) (live : SurvivesTo Y (a+ticks Y a n+11)) :
    ∃ i, ticks Y a n≤i ∧ i≤ticks Y a n+2 ∧ thresholdAt Y a n i := by
  let t := ticks Y a n
  let w := width Y a t
  obtain ⟨i,l,u,h⟩ := smallEnd (n:=t) nz late
  have m : ones Y a t≤ones Y a i := by
    have r := appendOnes Y a t (i-t)
    rw [Nat.add_sub_of_le l] at r;omega
  have b := balance (n:=i) (w:=w) nz late (by unfold w width;omega)
  have e := observe z live
  have size : 2*w≤Y.log2+a+t+6 := by unfold w width;omega
  refine ⟨i,l,u,?_⟩
  unfold thresholdAt
  dsimp
  unfold w t at *
  omega

theorem rejected {Y a n : Nat} (nz : Y≠0) (late : Y.log2+1<a)
    (start : readBit Y 0=false) (z : readBit Y a=false)
    (bad : ∀ i, ticks Y a n≤i → i≤ticks Y a n+2 → ¬thresholdAt Y a n i) :
    ∃ j, j≤(a+ticks Y a n+14)/10 ∧ ¬Interior.valid (Spatial.orbit Y j) := by
  apply Classical.byContradiction
  intro none
  have ok : TenFilm.Good Y ((a+ticks Y a n+14)/10+1) :=
    fun j l => Classical.byContradiction (fun e => none ⟨j,by omega,e⟩)
  obtain ⟨i,l,u,h⟩ := required (n:=n) nz late z
    (survivesTo_mono (by omega) (livePrefix start (by omega) ok))
  exact bad i l u h

#print axioms observe
#print axioms required
#print axioms rejected
end CountLift.Header.AltFilm
