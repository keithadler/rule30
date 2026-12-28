import LagDrift
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier MixedClock GapBalance
namespace GapDrift
set_option maxHeartbeats 3000000

/-- States are indexed by the gap about to be predicted. The update need only
be deterministic when the prediction succeeds. After an error it may restart. -/
structure Model (y t p : Nat) where
  state : Nat → Nat
  guess : Nat → Nat
  next : Nat → Nat
  small : ∀ i, state i < p
  update : ∀ i, guess (state i) = gap y (atGap y t i) → state (i+1)=next (state i)

variable {y t p k : Nat}

def mistake (m : Model y t p) (i : Nat) :=
  if m.guess (m.state i)=gap y (atGap y t i) then 0 else 1

theorem monotone {i j : Nat} (l : i≤j) :
    atGap y t i≤atGap y t j := by
  have a := (MixedClock.span y (atGap y t i) (j-i)).1
  rw [← joinGap,Nat.add_sub_of_le l] at a
  omega

theorem conflict {i j : Nat} (m : Model y t p) (nz : Separated y k) (z : readBit y t=false)
    (l : i<j) (same : m.state i=m.state j)
    (live : SurvivesTo y (k+2*atGap y t j+11)) :
    ∃ r, i≤r ∧ atGap y t r≤k+2*atGap y t j ∧ mistake m r=1 := by
  have a := (MixedClock.span y (atGap y t i) (j-i)).1
  rw [← joinGap,Nat.add_sub_of_le (Nat.le_of_lt l)] at a
  have lt : atGap y t i<atGap y t j := by omega
  obtain ⟨d,_,cap,ne⟩ := splitBy nz lt
    (zeroAt z i (survivesTo_mono (by omega) live))
    (zeroAt z j (survivesTo_mono (by omega) live)) live
  rw [← joinGap] at cap
  rw [← joinGap,← joinGap] at ne
  apply Classical.byContradiction
  intro none
  have correct (r : Nat) (lo : i≤r) (hi : r≤j+d) :
      m.guess (m.state r)=gap y (atGap y t r) := by
    apply Classical.byContradiction
    intro wrong
    exact none ⟨r,lo,Nat.le_trans (monotone hi) cap,by simp [mistake,wrong]⟩
  have agree (n : Nat) (h : n≤d) : m.state (i+n)=m.state (j+n) := by
    induction n with
    | zero => exact same
    | succ n ih =>
      rw [← Nat.add_assoc,← Nat.add_assoc,m.update _ (correct (i+n) (by omega) (by omega)),
        m.update _ (correct (j+n) (by omega) (by omega)),ih (by omega)]
  apply ne
  rw [← correct (i+d) (by omega) (by omega),← correct (j+d) (by omega) (by omega),agree d (by omega)]

def bound (k t p n : Nat) := reach (k+20*p) t n

theorem errors {n : Nat} (m : Model y t p) (nz : Separated y k) (z : readBit y t=false)
    (live : SurvivesTo y (bound k t p n+1)) :
    ∃ i, atGap y t i≤bound k t p n ∧ n≤count (mistake m) 0 i := by
  induction n with
  | zero => exact ⟨0,Nat.le_refl _,by omega⟩
  | succ n ih =>
    have step : bound k t p (n+1)=k+20*p+2*bound k t p n+10 := rfl
    rw [step] at live ⊢
    obtain ⟨i,l,c⟩ := ih (survivesTo_mono (by omega) live)
    obtain ⟨u,v,lt,hi,eq⟩ := collide p (fun j => m.state (i+j)) (fun _ _ => m.small _)
    have lim := (MixedClock.span y (atGap y t i) v).2
    rw [← joinGap] at lim
    obtain ⟨r,lo,cap,err⟩ := conflict (i:=i+u) (j:=i+v) m nz z (by omega) eq
      (survivesTo_mono (by omega) live)
    refine ⟨r+1,?_,?_⟩
    · rw [atGap,advance]
      have := sizeGap y (atGap y t r)
      omega
    rw [count,Nat.zero_add,err]
    exact Nat.succ_le_succ (Nat.le_trans c (increasing (by omega)))

#print axioms conflict
#print axioms errors
end GapDrift
