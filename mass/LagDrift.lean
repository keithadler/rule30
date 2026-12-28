import LagEvents
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier MixedClock GapBalance
namespace GapDrift
set_option maxHeartbeats 3000000

/-- Moving the window forward one gap deletes the first digit and admits the next. -/
theorem slide (f : Nat → Nat) (p i : Nat) :
    count f (i+1) p + fall f p i = count f i p + rise f p i := by
  have a := GapBalance.add f i 1 p
  rw [Nat.add_comm 1 p,count] at a
  simp only [count,Nat.zero_add,Nat.add_zero] at a
  unfold fall rise
  omega

theorem telescope (f : Nat → Nat) (p i : Nat) :
    count f i p + down f p i = count f 0 p + up f p i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h := slide f p i
    unfold up down at *
    simp only [count,Nat.zero_add]
    omega

theorem limit (y t p i : Nat) : count (tens y t) i p≤p := by
  induction p with
  | zero => exact Nat.le_refl _
  | succ p ih =>
    rw [count]
    have := GapBalance.bits y t (i+p)
    omega

def deadline (k t p m : Nat) := reach k (t+10*p) (p+2*m-1)+1

theorem oscillation {y t p m k : Nat} (nz : Separated y k) (z : readBit y t=false) (pos : 0<p)
    (live : SurvivesTo y (deadline k t p m)) :
    ∃ i, atGap y t (i+p)<deadline k t p m ∧
      m≤up (tens y t) p i ∧ m≤down (tens y t) p i := by
  unfold deadline at *
  obtain ⟨i,l,h⟩ := witness (n:=p+2*m-1) nz z pos (MixedClock.span y t p).2 live
  have e := telescope (tens y t) p i
  have u := limit y t p 0
  have v := limit y t p i
  exact ⟨i,by omega,by omega,by omega⟩

theorem forced_moves {y t p k : Nat} (nz : Separated y k) (z : readBit y t=false) (pos : 0<p)
    (live : SurvivesTo y (deadline k t p 1)) :
    (∃ i, atGap y t (i+p+1)<deadline k t p 1 ∧
      count (tens y t) i p < count (tens y t) (i+1) p) ∧
    (∃ i, atGap y t (i+p+1)<deadline k t p 1 ∧
      count (tens y t) (i+1) p < count (tens y t) i p) := by
  obtain ⟨n,b,a,c⟩ := oscillation (m:=1) nz z pos live
  have hit (f : Nat → Nat) (n : Nat) (h : 1≤count f 0 n) : ∃ i, i<n ∧ 0<f i := by
    induction n with
    | zero => simp [count] at h
    | succ j ih =>
      rw [count,Nat.zero_add] at h
      by_cases e : f j=0
      · obtain ⟨i,l,w⟩ := ih (by omega)
        exact ⟨i,by omega,w⟩
      exact ⟨j,by omega,by omega⟩
  have time (i : Nat) (l : i<n) : atGap y t (i+p+1)<deadline k t p 1 := by
    have h := (MixedClock.span y (atGap y t (i+p+1)) (n-i-1)).1
    rw [← joinGap,show i+p+1+(n-i-1)=n+p by omega] at h
    omega
  constructor
  · obtain ⟨i,l,e⟩ := hit _ n a
    have h := slide (tens y t) p i
    unfold rise at e h
    unfold fall at h
    exact ⟨i,time i l,by omega⟩
  obtain ⟨i,l,e⟩ := hit _ n c
  have h := slide (tens y t) p i
  unfold fall at e h
  unfold rise at h
  exact ⟨i,time i l,by omega⟩

#print axioms oscillation
#print axioms forced_moves
end GapDrift
