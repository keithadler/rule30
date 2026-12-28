import CodedBalance
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier MixedClock
namespace GapBalance
set_option maxHeartbeats 4000000

def tens (y t i : Nat) := if gap y (atGap y t i)=10 then 1 else 0

theorem bits (y t i : Nat) : tens y t i≤1 := by unfold tens;split <;> omega

theorem elapsed (y t i n : Nat) :
    atGap y t (i+n)=atGap y t i+6*n+4*count (tens y t) i n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [← Nat.add_assoc,atGap,advance,count,ih]
    have := sizeGap y (atGap y t (i+n))
    unfold tens at *
    rw [ih] at this
    simp only [ih]
    split <;> omega

theorem encoded {y t B : Nat} (z : readBit y t=false)
    (live : SurvivesTo y (t+10*B+1)) : Coded y t 6 4 B (tens y t) := by
  refine ⟨fun _ k => decide (0<k),?_⟩
  intro i hi k hk
  have l := (span y t i).2
  have s := survivesTo_mono (by omega : atGap y t i+11≤_) live
  have u := gap_spec s (zeroAt z i s)
  have eq : gap y (atGap y t i)=6+4*tens y t i := by
    have := sizeGap y (atGap y t i)
    unfold tens;split <;> omega
  have a := elapsed y t 0 i
  rw [Nat.zero_add,atGap] at a
  have t0 : start (tens y t) 6 4 t i=atGap y t i := a.symm
  rw [t0,u k (by omega),decide_eq_decide];omega

theorem finite {y t K : Nat} (nz : y≠0) (z : readBit y t=false)
    (bound : y.log2+t+16≤6*K) (live : SurvivesTo y (t+420*K+1)) :
    ¬Balanced (tens y t) (42*K) :=
  coded_failure nz (by decide) (bits y t) bound (by omega)
    (encoded z (survivesTo_mono (by omega) live))
#print axioms finite
end GapBalance
