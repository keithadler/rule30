import ShiftSeparation
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier MixedClock GapBalance
namespace GapDrift
set_option maxHeartbeats 3000000

/-- Budget for n successive disagreements, in physical ticks. -/
def reach (k a : Nat) : Nat → Nat
  | 0 => a
  | n+1 => k+2*reach k a n+10

theorem formula (k a n : Nat) :
    reach k a n + (k+10) = 2^n*(a+(k+10)) := by
  induction n with
  | zero => simp [reach]
  | succ n ih =>
    rw [reach,Nat.pow_succ',Nat.mul_assoc,← ih]
    omega

def rise (f : Nat → Nat) (p i : Nat) := f (i+p)-f i
def fall (f : Nat → Nat) (p i : Nat) := f i-f (i+p)
def up (f : Nat → Nat) (p n : Nat) := count (rise f p) 0 n
def down (f : Nat → Nat) (p n : Nat) := count (fall f p) 0 n

theorem increasing {f : Nat → Nat} {i j : Nat} (le : i≤j) :
    count f 0 i≤count f 0 j := by
  have a := GapBalance.add f 0 i (j-i)
  rw [Nat.add_sub_of_le le] at a
  omega

theorem step {f : Nat → Nat} {i p : Nat} (diff : f i≠f (i+p)) :
    up f p i + down f p i + 1 ≤ up f p (i+1) + down f p (i+1) := by
  unfold up down
  simp only [count]
  simp only [Nat.zero_add,rise,fall]
  omega

theorem witness {y t p a n k : Nat} (nz : Separated y k) (z : readBit y t=false) (pos : 0<p)
    (start : atGap y t p≤a) (live : SurvivesTo y (reach k a n+1)) :
    ∃ i, atGap y t (i+p)≤reach k a n ∧
      n≤up (tens y t) p i + down (tens y t) p i := by
  induction n with
  | zero => exact ⟨0,by simpa [reach] using start,by omega⟩
  | succ n ih =>
    rw [reach] at live ⊢
    obtain ⟨i,limit,many⟩ := ih (survivesTo_mono (by omega) live)
    have earlier := (MixedClock.span y (atGap y t i) p).1
    rw [← joinGap] at earlier
    have lt : atGap y t i < atGap y t (i+p) := by omega
    obtain ⟨d,_,cap,ne⟩ := splitBy nz lt
      (zeroAt z i (survivesTo_mono (by omega) live))
      (zeroAt z (i+p) (survivesTo_mono (by omega) live)) (survivesTo_mono (by omega) live)
    rw [← joinGap,show i+p+d=i+d+p by omega] at cap
    rw [← joinGap,← joinGap,show i+p+d=i+d+p by omega] at ne
    have diff : tens y t (i+d)≠tens y t (i+d+p) := by
      have := sizeGap y (atGap y t (i+d))
      have := sizeGap y (atGap y t (i+d+p))
      unfold tens
      split <;> split <;> omega
    refine ⟨i+d+1,?_,?_⟩
    · rw [show i+d+1+p=i+d+p+1 by omega,atGap,advance]
      have := sizeGap y (atGap y t (i+d+p))
      omega
    exact Nat.le_trans (Nat.succ_le_succ (Nat.le_trans many
      (Nat.add_le_add (increasing (Nat.le_add_right i d)) (increasing (Nat.le_add_right i d))))) (step diff)
end GapDrift
