import AltWindow
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier MixedClock Rule30PeriodicThreeFive
namespace CountLift.Header.AltFilm
set_option maxHeartbeats 2000000

def len (Y t i : Nat) := gap Y (atGap Y t i)

/-- Number of equal adjacent pairs in the first n+1 gaps. -/
def equalPairs (Y t : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if len Y t n=len Y t (n+1) then equalPairs Y t n+1 else equalPairs Y t n

def anchor (Y t : Nat) : Nat → Nat
  | 0 => t
  | n+1 => if len Y t n=len Y t (n+1) then atGap Y t (n+1) else anchor Y t n

def aligned (Y a b : Nat) := a≤b ∧ follows Y a b ∧
  (phase (gap Y a)+(b-a))%16=phase (gap Y b)

theorem initial (Y t : Nat) : aligned Y t t := by
  refine ⟨by omega,fun i h => by omega,?_⟩
  simp [phase];split <;> decide

theorem join {Y a b : Nat} (x : aligned Y a b) (z : readBit Y b=false)
    (s : SurvivesTo Y (b+11)) : follows Y a (advance Y b) := by
  obtain ⟨le,h,c⟩ := x
  intro i l
  by_cases e : a+i<b
  · exact h _ e
  have w := block z s (a+i-b) (by omega)
  rw [Nat.add_sub_of_le (by omega : b≤a+i),← c] at w
  unfold boundary at *
  rwa [Nat.mod_add_mod,show phase (gap Y a)+(b-a)+(a+i-b)=phase (gap Y a)+i by omega] at w

theorem extend {Y a b : Nat} (x : aligned Y a b) (z : readBit Y b=false)
    (s : SurvivesTo Y (b+11)) (flip : gap Y b≠gap Y (advance Y b)) :
    aligned Y a (advance Y b) := by
  have le := x.1
  have c := x.2.2
  refine ⟨by unfold advance;omega,join x z s,?_⟩
  have u := sizeGap Y b
  have v := sizeGap Y (advance Y b)
  rw [show advance Y b-a=b-a+gap Y b by unfold advance;omega,←Nat.add_assoc,
    ← Nat.mod_add_mod,c]
  unfold phase
  split <;> split <;> omega

theorem control {Y t n : Nat} (nz : Y≠0) (z : readBit Y t=false)
    (live : SurvivesTo Y (atGap Y t n+11)) :
    aligned Y (anchor Y t n) (atGap Y t n) ∧
    357^equalPairs Y t n*weight Y (anchor Y t n) ≤ 650^equalPairs Y t n*weight Y t := by
  induction n with
  | zero => exact ⟨initial _ _,Nat.le_refl _⟩
  | succ n ih =>
    have s : SurvivesTo Y (atGap Y t n+11) := by
      rw [atGap,advance] at live
      exact survivesTo_mono (by omega) live
    obtain ⟨a,b⟩ := ih s
    have u := zeroAt z n s
    rw [anchor,equalPairs]
    split
    · refine ⟨initial _ _,?_⟩
      have c := cost nz (b:=advance Y (atGap Y t n)) (by have := a.1;unfold advance;omega) (join a u s)
      rw [atGap,Nat.pow_succ,Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc]
      refine Nat.le_trans (Nat.mul_le_mul_left _ c) ?_
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ b
    · rename_i flip
      exact ⟨extend a u s flip,b⟩

theorem necessary {Y t n : Nat} (nz : Y≠0) (z : readBit Y t=false)
    (live : SurvivesTo Y (atGap Y t n+11)) :
    357^(equalPairs Y t n+1)*weight Y (atGap Y t (n+1)) ≤
    650^(equalPairs Y t n+1)*weight Y t := by
  obtain ⟨a,b⟩ := control nz z live
  have l : anchor Y t n≤advance Y (atGap Y t n) := by
    have := a.1;unfold advance;omega
  have c := cost nz l (join a (zeroAt z n live) live)
  rw [atGap,Nat.pow_succ,Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc]
  refine Nat.le_trans (Nat.mul_le_mul_left _ c) ?_
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ b

#print axioms necessary
end CountLift.Header.AltFilm
