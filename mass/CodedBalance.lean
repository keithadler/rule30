import BranchSpacing
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier MixedClock

namespace GapBalance
set_option maxHeartbeats 3000000

/-- Time of block i, with symbol zero lasting d ticks and one lasting d+e. -/
def start (f : Nat → Nat) (d e t i : Nat) := t+d*i+e*count f 0 i

variable {y t d e B K : Nat} {f : Nat → Nat}

theorem time_add (f : Nat → Nat) (d e t i n : Nat) :
    start f d e t (i+n)=start f d e t i+d*n+e*count f i n := by
  unfold start
  rw [add f 0 i n,Nat.zero_add,Nat.mul_add,Nat.mul_add]
  omega

theorem time_step (f : Nat → Nat) (d e t i : Nat) :
    start f d e t (i+1)=start f d e t i+(d+e*f i) := by
  rw [time_add];simp [count,Nat.add_assoc]

/-- Any two observation blocks, possibly of different lengths.
No restriction on the trace preceding or following the encoded interval. -/
def Coded (y t d e B : Nat) (f : Nat → Nat) :=
  ∃ w : Nat → Nat → Bool, ∀ i, i<B → ∀ k, k<d+e*f i →
    readBit y (start f d e t i+k)=w (f i) k

theorem copy {i j n : Nat} (c : Coded y t d e B f) (a : i+n≤B) (b : j+n≤B)
    (same : EqAt f i j n) :
    ∀ k, k<d*n+e*count f i n →
      readBit y (start f d e t i+k)=readBit y (start f d e t j+k) := by
  obtain ⟨w,h⟩ := c
  induction n with
  | zero => simp [count]
  | succ n ih =>
    intro k l
    have prev : EqAt f i j n := fun u hu => same u (by omega)
    by_cases lt : k<d*n+e*count f i n
    · exact ih (by omega) (by omega) prev _ lt
    let r := k-(d*n+e*count f i n)
    have small : r<d+e*f (i+n) := by
      rw [Nat.mul_succ,count,Nat.mul_add] at l
      unfold r;omega
    have eq := same n (by omega)
    have x := h (i+n) (by omega) r small
    have z := h (j+n) (by omega) r (by rw [← eq];exact small)
    rw [time_add,eq,show start f d e t i+d*n+e*count f i n+r=start f d e t i+k by unfold r;omega] at x
    rw [time_add,← counts prev,
        show start f d e t j+d*n+e*count f i n+r=start f d e t j+k by unfold r;omega] at z
    exact x.trans z.symm

theorem coded_failure (nz : y≠0) (pos : 0<d) (bits : ∀ i, f i≤1)
    (cap : y.log2+t+e+2*d≤d*K) (big : 0<K) (c : Coded y t d e (42*K) f) :
    ¬Balanced f (42*K) := by
  intro b
  apply incompatible big bits b
  intro i j n lt room same
  apply Nat.le_of_not_gt
  intro bad
  have earlier : start f d e t i < start f d e t j := by
    have x := time_add f d e t i (j-i)
    rw [Nat.add_sub_of_le (by omega : i≤j)] at x
    have := Nat.mul_pos pos (by omega : 0<j-i)
    omega
  obtain ⟨k,l,ne⟩ := distinguish nz earlier
  apply ne
  apply copy c (by omega) room same
  have bal := Nat.mul_le_mul_left e (b 0 i j (by omega) (by omega))
  rw [Nat.mul_succ] at bal
  have grow := Nat.mul_lt_mul_of_pos_left bad pos
  rw [Nat.mul_add,Nat.mul_add d n,Nat.mul_comm d 2] at grow
  have subs := add f i j (n-j)
  rw [Nat.add_sub_of_le (by omega : j≤n)] at subs
  have extra := Nat.mul_le_mul_left e (show count f i j≤count f i n by omega)
  unfold start at l
  omega

#print axioms coded_failure
end GapBalance
