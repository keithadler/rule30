import ChainBarrier
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Frame80 MixedClock Rule30LateTwins History
namespace FiniteRun
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048

/-- Every positive displacement divisible by eight exposes a difference
in the first fifteen overlapping bits, even for unrelated phases. -/
private theorem apart : s1200.all (fun x => (List.range 150).all fun m =>
    s1200.all fun z => decide ((x >>> (8*(m+1)))%2^15 ≠ z%2^15)) = true := by
  decide +kernel

theorem separate {x z p : Nat} (a : x∈s1200) (b : z∈s1200)
    (pos : 0<p) (e : p%8=0) : (x >>> p)%2^15 ≠ z%2^15 := by
  have f (m : Nat) (l : m<150) := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp apart _ a) m (List.mem_range.mpr l)) _ b)
  by_cases small : p≤1200
  · rw [show p=8*(p/8-1+1) by omega]
    exact f _ (by omega)
  have bound : s1200.all (fun x => decide (x<2^1200))=true := by decide +kernel
  have lt := of_decide_eq_true (List.all_eq_true.mp bound _ a)
  have g := f 149 (by decide)
  rw [show 8*(149+1)=1200 by decide,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt lt] at g
  rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt
    (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) (by omega : 1200≤p)))]
  exact g

theorem overlap_bound {x z q p m : Nat} (a : x >>> q ∈ s1200)
    (b : z >>> (q+p) ∈ s1200) (pos : 0<p) (e : p%8=0) (low : x%2^m=z%2^m) :
    m<q+p+15 := by
  apply Classical.byContradiction
  intro bad
  apply separate a b pos e
  rw [← Nat.shiftRight_add]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_shiftRight]
  by_cases lt : i<15
  · have h := congrArg (fun a : Nat => a.testBit (q+p+i)) low
    simp only [Nat.testBit_mod_two_pow,decide_eq_true (by omega : q+p+i<m),Bool.true_and] at h
    rw [h]
  simp [lt]

def Settled (i x : Nat) := iter F 98 x >>> (i+98-1199) ∈ s1200

theorem upper {i j x z r : Nat} (wide : 1101≤i) (lt : i<j) (phase : i%8=j%8)
    (left : Settled i x) (right : Settled j z) (split : SplitAt x z r) :
    r+989≤j := by
  by_cases big : 98≤r
  · have low := ((inward_distinction_wavefront_and_first_trace_diff x z r
      split.1 split.2).1 98 big).1
    unfold Settled at right
    rw [show j+98-1199=i+98-1199+(j-i) by omega] at right
    have := overlap_bound left right (by omega) (by omega) low
    omega
  omega

theorem at98 {i n u h x Y : Nat} (wide : 1209≤i) (orb : Orbit i h n Y)
    (eq : iter F 98 x=iter F (8*u+98-delay n) Y) : Settled (i+8*u) x := by
  have := delay_range n
  unfold Settled
  rw [eq,show i+8*u+98-1199=i+delay n-1199+(8*u+98-delay n) by omega,
    iter_F_shiftRight]
  exact History.stays orb.1 _

def Possible (i h N : Nat) := ∃ Y, Orbit i h N Y ∧ Realized i h N 124 Y

theorem lower {i h N : Nat} (head : h∈reps) (wide : 1209≤i) (l : 8*N+1156≤i) :
    Possible i h N := build head wide (by omega)

theorem necessary {i h N : Nat} (wide : 1209≤i) (possible : Possible i h N) :
    8*N+1073≤i := by
  obtain ⟨Y,orb,all⟩ := possible
  obtain ⟨x,z,_,_,d,mx,mz⟩ := all 0 (by omega) code (by decide +kernel)
  have a := at98 wide orb (u:=0) mx
  have b := at98 wide orb (u:=2) (x:=z) (by
    rw [show 8*2+98=8*0+114 by decide]; exact mz)
  have := upper (by omega) (by omega) (by omega) a b d
  omega
#print axioms upper
#print axioms lower
#print axioms necessary
end FiniteRun
