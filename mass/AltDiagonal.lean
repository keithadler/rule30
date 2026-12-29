import AltTable
import DiagonalExcess
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier MixedClock
namespace CountLift.Header.AltFilm
open DiagonalLedger
set_option maxHeartbeats 2000000

def doubles (g Y a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => doubles g Y a n + if len Y a n=g ∧ len Y a (n+1)=g then 1 else 0

def ends (Y a n : Nat) :=
  (if len Y a 0=6 then 1 else 0)+(if len Y a n=6 then 1 else 0)

theorem totals {Y a : Nat} (n : Nat) :
    doubles 6 Y a n+doubles 10 Y a n=equalPairs Y a n ∧
    8*(n+1)+2*doubles 10 Y a n+2=
    atGap Y a (n+1)-a+2*doubles 6 Y a n+2*ends Y a n := by
  unfold ends
  have first : len Y a 0=6 ∨ len Y a 0=10 := sizeGap _ _
  induction n with
  | zero =>
    have e : atGap Y a 1=a+len Y a 0 := rfl
    rw [doubles,doubles,equalPairs,e]
    split <;> omega
  | succ n ih =>
    have x : len Y a n=6 ∨ len Y a n=10 := sizeGap _ _
    have y : len Y a (n+1)=6 ∨ len Y a (n+1)=10 := sizeGap _ _
    have l := (MixedClock.span Y a (n+1)).1
    have e : atGap Y a (n+1+1)=atGap Y a (n+1)+len Y a (n+1) := rfl
    rw [doubles,doubles,equalPairs,e]
    rcases x with p|p <;> rcases y with q|q <;> simp [p,q] at ih ⊢ <;> omega

theorem appendOnes (Y a n m : Nat) :
    ones Y a (n+m)=ones Y a n+ones Y (a+n) m := by
  unfold ones acc
  induction m with
  | zero => simp [sum]
  | succ m ih =>
    rw [←Nat.add_assoc,sum,ih,sum]
    simp only [Nat.add_assoc]

theorem blockOnes {Y a : Nat} (z : readBit Y a=false) (s : SurvivesTo Y (a+11)) :
    ones Y a (gap Y a)+1=gap Y a := by
  have partialCount (j : Nat) (l : j<gap Y a) : ones Y a j=j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have e := gap_spec s z (j+1) (by omega)
      rw [decide_eq_true (by omega : 0<j+1 ∧ j+1<gap Y a)] at e
      unfold ones acc at *
      rw [sum,ih (by omega)];simp only [Nat.add_assoc,e];rfl
  have g := sizeGap Y a
  have eq := gap_spec s z (gap Y a) (by omega)
  simp only [Nat.lt_irrefl,and_false,decide_false] at eq
  let j := gap Y a-1
  have l : j+1=gap Y a := by unfold j;omega
  have h := partialCount j (by omega)
  rw [←l]
  unfold ones acc at h ⊢
  rw [sum,h];simp only [Nat.add_assoc a j 1,l,eq]
  change j+0+1=_
  omega

theorem exactOnes {Y a n : Nat} (z : readBit Y a=false)
    (live : SurvivesTo Y (atGap Y a n+11)) :
    ones Y a (atGap Y a n-a)+n=atGap Y a n-a := by
  induction n with
  | zero => simp [atGap,ones,acc,sum]
  | succ n ih =>
    rw [atGap,advance] at live ⊢
    have s := survivesTo_mono (show atGap Y a n+11≤_ by omega) live
    have p := blockOnes (zeroAt z n s) s
    have := ih s
    have l := (MixedClock.span Y a n).1
    rw [show atGap Y a n+gap Y (atGap Y a n)-a=atGap Y a n-a+gap Y (atGap Y a n) by omega,
      appendOnes,Nat.add_sub_of_le (by omega)]
    omega
#print axioms totals
#print axioms exactOnes
end CountLift.Header.AltFilm
