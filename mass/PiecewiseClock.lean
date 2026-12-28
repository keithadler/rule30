import GateHistory
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier Endpoint MixedClock
namespace Continuation
set_option maxHeartbeats 3000000

/-- Different start times on every nonzero orbit separate by the later marker. -/
theorem separate_times {y a b : Nat} (nz : y≠0) (late : 21994≤a) (lt : a<b) :
    trace (iter F a y) (y.log2+b-4840) ≠ trace (iter F b y) (y.log2+b-4840) := by
  intro h
  have x := FifthBand.ready.2 y nz a (y.log2+a-4859) late (by omega)
  have z := FifthBand.ready.2 y nz b (y.log2+b-4859) (by omega) (by omega)
  rw [show y.log2+b-4840=y.log2+b-4859+19 by omega] at h
  have e := (decode x z (by omega) h).1
  omega

/-- Positions here are relative to the marked row, 24 ticks after V. -/
def Periodic (Z a n p : Nat) := ∀ i, i+p<n → readBit Z (a+i)=readBit Z (a+p+i)

theorem limit {r b V a n p : Nat} (tip : b∈tips) (g : Gate r b V) (pos : 0<p)
    (h : Periodic (iter F 24 V) a n p) : n<r+a+2*p+19 := by
  apply Nat.lt_of_not_ge
  intro big
  let Z := iter F 24 V
  have edge (s : Nat) : iter F s Z >>> (r+s)∈FifthBand.band := by
    have k := stable tip g (24+s) (by omega)
    rwa [iter_F_add,Nat.add_sub_cancel_left] at k
  have same : trace (iter F a Z) (r+(a+p)+19)=trace (iter F (a+p) Z) (r+(a+p)+19) := by
    apply List.ext_getElem
    · simp [trace_length]
    intro i hi _
    rw [trace_length] at hi
    rw [trace_getElem _ _ _ hi,trace_getElem _ _ _ hi]
    exact (reading _ _ _).trans ((h i (by omega)).trans (reading _ _ _).symm)
  have eq := (decode (edge a) (edge (a+p)) (by omega) same).1
  omega

/-- Each piece can use a different nonempty period and arbitrary phase.
A piece shorter than its period imposes no restrictions. -/
def Pieces (Z P : Nat) : Nat → Nat → Nat → Prop
  | 0, _, n => n=0
  | k+1, a, n => ∃ l p, l≤n ∧ 0<p ∧ p≤P ∧ Periodic Z a l p ∧ Pieces Z P k (a+l) (n-l)

theorem budget {r b V P k a n : Nat} (tip : b∈tips) (g : Gate r b V)
    (h : Pieces (iter F 24 V) P k a n) :
    n+(r+a+2*P+18) ≤ 2^k*(r+a+2*P+18) := by
  induction k generalizing a n with
  | zero =>
    rw [Pieces] at h
    simp [h]
  | succ k ih =>
    obtain ⟨l,p,le,pos,hi,run,rest⟩ := h
    have cap := limit tip g pos run
    have sub := ih rest
    rw [Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans (by omega : _ ≤ n-l+(r+(a+l)+2*P+18))
      (Nat.le_trans sub (Nat.mul_le_mul_left _ (by omega)))

theorem failure {r b V P k : Nat} (tip : b∈tips) (g : Gate r b V) :
    ¬Pieces (iter F 24 V) P k 0 ((2^k-1)*(r+2*P+18)+1) := by
  intro pieces
  have h := budget tip g pieces
  simp only [Nat.add_zero] at h
  have e := Nat.sub_add_cancel (show 1≤(2:Nat)^k from Nat.pow_pos (by decide))
  have m := congrArg (fun a => a*(r+2*P+18)) e
  simp only [Nat.add_mul,Nat.one_mul] at m
  omega
#print axioms separate_times
#print axioms limit
#print axioms failure
end Continuation
