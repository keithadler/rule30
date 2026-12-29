import Drop
import Ruliology.CellularAutomata.Rule30ZeroCoastBridge
import Ruliology.CellularAutomata.Rule30PeriodTwoWidth13
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier
namespace DiagonalLedger
set_option maxHeartbeats 1200000

/-- Same orientation as PrizeKit Rule30AntidiagonalGray, with index m+1 there.
We count cells directly so the far endpoint of each finite window is explicit. -/
def D (Y m j : Nat) := if j≤m then (iter F (m-j) Y).testBit j else false
def b (v : Bool) : Nat := if v then 1 else 0
def sum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | w+1 => sum f w + f w
def mass (Y m w : Nat) := sum (fun j => b (D Y m j)) w
def pairs (Y m w : Nat) := sum (fun j => b (D Y m j && D Y m (j+1))) w
def rises (Y m w : Nat) := sum (fun j => b (D Y m j && !D Y (m-1) j)) w
def carry (Y m j : Nat) := if j=0 then false else D Y (m-1) (j-1) && D Y m (j-1)

theorem high {Y m j : Nat} (nz : Y≠0) (h : Y.log2+m<2*j) : D Y m j=false := by
  unfold D
  split
  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
      (Rule30PeriodTwoWidth13.iter_top Y nz (m-j)).1 (Nat.pow_le_pow_right (by decide) (by omega)))
  rfl

theorem law {Y m : Nat} (nz : Y≠0) (late : Y.log2<m) (j : Nat) :
    D Y (m+1) j=xor (D Y (m+1) (j+1))
      (D Y m j || (if j=0 then false else D Y (m-1) (j-1))) := by
  by_cases l : j≤m
  · unfold D
    rw [ite_eq_left (by omega : j≤m+1),ite_eq_left (by omega : j+1≤m+1),ite_eq_left l,
      show m+1-j=m-j+1 by omega,iter,F_testBit]
    by_cases e : j=0
    · simp [e]
    rw [ite_eq_right e,ite_eq_right e,ite_eq_left (by omega : j-1≤m-1),
        show m-1-(j-1)=m-j by omega,Nat.add_sub_add_right]
  rw [high nz (by omega),high nz (by omega),high nz (by omega),ite_eq_right (by omega : j≠0)]
  rw [high nz (by omega)];rfl

theorem splitCell {Y m : Nat} (nz : Y≠0) (late : Y.log2+1<m) (j : Nat) :
    b (xor (D Y (m+1) j) (D Y (m+1) (j+1)))=b (D Y m j)+b (carry Y m j) := by
  rw [law nz (by omega)]
  cases j with
  | zero => simp only [carry,ite_true];cases D Y (m+1) 1 <;> cases D Y m 0 <;> rfl
  | succ j =>
    have h : D Y (m-1) j=true → D Y m j= !D Y m (j+1) := by
      intro l
      have a := law (m:=m-1) nz (by omega) j
      rw [show m-1+1=m by omega,l] at a
      simpa using a
    simp only [carry,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
    cases e : D Y (m-1) j with
    | false => cases D Y (m+1) (j+1+1) <;> cases D Y m (j+1) <;> rfl
    | true => rw [h e];cases D Y m (j+1) <;> cases D Y (m+1) (j+1+1) <;> rfl

theorem cellCount (u v p q : Bool) :
    2*b u+b v+b (p && !q)+b (q && p)=b (xor u v)+b u+2*b (u && v)+b p ∧
    2*b u+b v+2*b p+b q+b (xor u v)≤3+b u+b p+b (q && p) := by
  cases u <;> cases v <;> cases p <;> cases q <;> decide

theorem totals {Y m : Nat} (nz : Y≠0) (late : Y.log2+1<m) (w : Nat) :
    2*mass Y (m+1) w+b (D Y (m+1) w)+rises Y m w+b (carry Y m w)=
      2*mass Y m w+b (D Y (m+1) 0)+2*pairs Y (m+1) w ∧
    2*mass Y (m+1) w+b (D Y (m+1) w)+2*mass Y m w+mass Y (m-1) w≤
      3*w+b (D Y (m+1) 0)+b (carry Y m w) := by
  unfold mass pairs rises
  induction w with
  | zero => simp [sum,carry,b]
  | succ j ih =>
    have c := cellCount (D Y (m+1) j) (D Y (m+1) (j+1)) (D Y m j) (D Y (m-1) j)
    rw [splitCell nz late] at c
    have e : carry Y m (j+1)=(D Y (m-1) j && D Y m j) := rfl
    simp only [sum,e]
    omega

theorem full {Y m w : Nat} (nz : Y≠0) (late : Y.log2+1<m) (wide : Y.log2+m+2<2*w) :
    2*mass Y (m+1) w+rises Y m w=2*mass Y m w+b (readBit Y (m+1))+2*pairs Y (m+1) w ∧
    2*mass Y (m+1) w+2*mass Y m w+mass Y (m-1) w≤3*w+1 := by
  have e := totals nz late w
  have c : carry Y m w=false := by
    unfold carry
    rw [ite_eq_right (by omega : w≠0),high nz (by omega)];rfl
  have u : D Y (m+1) 0=readBit Y (m+1) := by simp [D,readBit]
  rw [high nz (by omega),c,u] at e
  have l : b (readBit Y (m+1))≤1 := by unfold b;split <;> decide
  have : b false=0 := rfl
  omega

def acc (f : Nat → Nat) (a n : Nat) := sum (fun j => f (a+j)) n
def newCells (Y a n w : Nat) := acc (fun j => rises Y j w) a n
def bonds (Y a n w : Nat) := acc (fun j => pairs Y (j+1) w) a n
def ones (Y a n : Nat) := acc (fun j => b (readBit Y (j+1))) a n

theorem balance {Y a n w : Nat} (nz : Y≠0) (late : Y.log2+1<a) (wide : Y.log2+a+n+1<2*w) :
    2*mass Y (a+n) w+newCells Y a n w =
    2*mass Y a w+ones Y a n+2*bonds Y a n w := by
  unfold newCells ones bonds acc
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    have e := (full (m:=a+n) (w:=w) nz (by omega) (by omega)).1
    have p := ih (by omega)
    simp only [sum,← Nat.add_assoc] at p ⊢
    omega
#print axioms balance
end DiagonalLedger
