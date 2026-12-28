import FactorBound
import MixedBalance
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier MixedClock GapBalance
namespace FactorGrowth
set_option maxHeartbeats 3500000

/-- A unique symbol at each position outside the allowed window. -/
def stop (f : Nat → Nat) (B i : Nat) := if i<B then f i else i+2

variable {f : Nat → Nat} {B i j n R N K D y t : Nat}

theorem inside (bits : ∀ i, f i≤1) (lt : i<j)
    (e : EqAt (stop f B) i j n) (pos : 0<n) : j+n≤B := by
  have x := e (n-1) (by omega)
  unfold stop at x
  have := bits (i+(n-1))
  split at x <;> split at x <;> omega

theorem cut (a : i+n≤B) (b : j+n≤B) :
    EqAt (stop f B) i j n ↔ EqAt f i j n := by
  have l (k : Nat) (h : k<n) : stop f B (i+k)=f (i+k) ∧ stop f B (j+k)=f (j+k) := by
    unfold stop;split <;> split <;> first | omega | exact ⟨rfl,rfl⟩
  constructor
  · intro e k h;rw [← (l k h).1,← (l k h).2];exact e k h
  intro e k h;rw [(l k h).1,(l k h).2];exact e k h

theorem uncut (room : R+N≤B) (rich : Rich (stop f B) R N D) :
    Rich f R N D := by
  obtain ⟨u,h,d⟩ := rich
  refine ⟨u,h,?_⟩
  intro p q lt l e
  have := h q l
  have := h p (by omega)
  exact d p q lt l ((cut (by omega) (by omega)).mpr e)

/-- A repeat longer than its later start forces a drop between the
two consecutive blocks of length j. -/
theorem drop_bound (nz : y≠0) (z : readBit y t=false)
    (live : SurvivesTo y (t+10*B+1)) (lt : i<j) (l : j≤n) (h : j+n≤B)
    (e : EqAt (tens y t) i j n) :
    6*(n-j)+4*count (tens y t) j j ≤ y.log2+t+4*count (tens y t) 0 j := by
  let f := tens y t
  have earlier : start f 6 4 t i < start f 6 4 t j := by
    have x := time_add f 6 4 t i (j-i)
    rw [Nat.add_sub_of_le (by omega : i≤j)] at x
    omega
  obtain ⟨k,hi,ne⟩ := distinguish nz earlier
  have len : 6*n+4*count f j n ≤ k := Nat.le_of_not_gt (fun bad =>
    ne ((copy (encoded z live) h (by omega : i+n≤B)
      (fun a ha => (e a ha).symm) k bad).symm))
  have sub := GapBalance.add f j j (n-j)
  rw [Nat.add_sub_of_le l] at sub
  unfold start at hi
  unfold f at *
  omega

def Drop (f : Nat → Nat) (B C : Nat) := ∃ j, 0<j ∧ 2*j≤B ∧
    count f j j+C<count f 0 j

theorem alternative {C : Nat} (nz : y≠0) (z : readBit y t=false)
    (live : SurvivesTo y (t+10*B+1)) (lim : y.log2+t+4*C≤6*K)
    (room : 2*N+2*D+K≤R) (fit : R+N≤B) (large : 9*D+8*K+8≤N) :
    Rich (tens y t) R N (N+D+1) ∨ Drop (tens y t) B C := by
  by_cases drop : Drop (tens y t) B C
  · exact .inr drop
  left
  apply uncut fit
  apply abundance _ room large
  intro i j n lt e
  apply Nat.le_of_not_gt
  intro big
  have h := inside (bits y t) lt e (by omega)
  have b := drop_bound nz z live lt (by omega) h ((cut (by omega) h).mp e)
  exact drop ⟨j,by omega,by omega,by omega⟩

/-- A comparison of successive equal length blocks, with no global
balance condition and no restriction on the history before t. -/
theorem gap_bound (nz : y≠0) (z : readBit y t=false)
    (large : 80*(y.log2+t+6)≤N) (live : SurvivesTo y (t+33*N+1)) :
    Rich (tens y t) (23*N/10) N (N+N/10+1) ∨ Drop (tens y t) (33*N/10) (N/80) := by
  apply alternative (K:=N/80-1) nz z (survivesTo_mono (by omega) live) <;> omega
#print axioms drop_bound
#print axioms gap_bound
end FactorGrowth
