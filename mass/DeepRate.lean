import DeepFlux
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier MixedClock
namespace DiagonalLedger
set_option maxHeartbeats 1600000

/-- Only positions j ≥ 9 enter this statistic. -/
def net (Y a i w : Nat) : Int :=
  (newCells Y a i w : Int) - newCells Y a i 9 -
  2*((bonds Y a i w : Int) - bonds Y a i 9)

theorem mono (f : Nat → Nat) {v w : Nat} (le : v≤w) : sum f v≤sum f w := by
  induction le with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

private theorem combine (u v x y z w A B C D E F n i L : Nat)
    (h1 : 2*A+x=2*B+z+2*u)
    (h2 : 2*C+y+i+E=2*D+z+2*v+F)
    (h3 : D≤B) (h4 : F≤1) (h5 : 5*A≤3*w+1) (h6 : 2*w≤L+n+6)
    (h7 : n≤i) :
    2*(n : Int)≤5*((x:Int)-y-2*((u:Int)-v))+3*L+25 := by omega

theorem deep {Y a n : Nat} (nz : Y≠0) (lo : Y.log2+1<a) (l : 12≤a)
    (live : SurvivesTo Y (a+n+3)) :
    ∃ i, n≤i ∧ i≤n+2 ∧
      2*(n : Int)≤5*net Y a i (width Y a n)+3*(Y.log2+a : Nat)+25 := by
  obtain ⟨i,p,q,s⟩ := smallEnd (n:=n) nz lo
  have w : 2*width Y a n≤Y.log2+a+n+6 := by unfold width;omega
  have e := balance (n:=i) (w:=width Y a n) nz lo (by unfold width;omega)
  have g := inside (n:=i) live nz lo (by omega) (by omega)
  have z : b (carry Y (a+i) 9)≤1 := by unfold b;split <;> decide
  refine ⟨i,p,q,?_⟩
  have r : mass Y a 9≤mass Y a (width Y a n) := by
    unfold mass
    exact mono (fun j => b (D Y a j)) (by unfold width;omega)
  exact combine _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e g r z s w p
#print axioms deep
end DiagonalLedger
