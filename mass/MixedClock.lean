import Band1200
import Drop
import Ruliology.CellularAutomata.Rule30ZeroCoastBridge

open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier
namespace MixedClock

/-- A finite witness for two pairs of identical space-time columns. -/
def cert (z b d p : Nat) (w : Nat → Bool) : Bool :=
  decide (trace z (b+d+2+p) = (List.range (b+d+2+p)).map (fun i => w (i%p))) &&
  (List.range p).all fun r =>
    let u := iter F r z
    (u.testBit b == u.testBit (b+d)) && (u.testBit (b+1) == u.testBit (b+1+d))

def Agree (x n d i : Nat) := ∀ t, t+i+d < n →
  (iter F t x).testBit i = (iter F t x).testBit (i+d)

theorem extend {x n d i : Nat} (a : Agree x n d i) (c : Agree x n d (i+1)) :
    Agree x n d (i+2) := by
  intro t h
  have e := c (t+1) (by omega)
  rw [show i+1+d=i+d+1 by omega] at e
  change (F (iter F t x)).testBit (i+1) = (F (iter F t x)).testBit (i+d+1) at e
  rw [testBit_F_succ,testBit_F_succ, a t (by omega), c t (by omega),
    show i+1+d=i+d+1 by omega] at e
  rw [show i+2+d=i+d+2 by omega]
  exact (show ∀ u v w : Bool, xor u w = xor v w → u=v by decide) _ _ _ e

theorem repeat_from {x n d p b z : Nat} {w : Nat → Bool}
    (pos : 0<p) (ok : cert z b d p w = true)
    (same : ∀ i, i<n → readBit x i = w (i%p)) :
    ∀ j, b≤j → Agree x (n-1) d j := by
  simp only [cert,Bool.and_eq_true,decide_eq_true_eq] at ok
  have pair (t : Nat) (h : t+b+d+2 ≤ n) :
      (iter F t x).testBit b = (iter F t x).testBit (b+d) ∧
      (iter F t x).testBit (b+1) = (iter F t x).testBit (b+1+d) := by
    let r := t%p
    have hr : r<p := Nat.mod_lt _ pos
    have m : iter F t x % 2^(b+d+2) = iter F r z % 2^(b+d+2) := by
      apply (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mp
      apply List.ext_getElem
      · rw [trace_length,trace_length]
      intro i hi _
      rw [trace_length] at hi
      have k : r+i < b+d+2+p := by omega
      have f := trace_getElem z _ _ k
      simp only [ok.1,List.getElem_map,List.getElem_range] at f
      rw [trace_getElem _ _ _ hi,trace_getElem _ _ _ hi,← iter_F_add,← iter_F_add,← f]
      change readBit x (t+i) = _
      rw [same _ (by omega)]
      unfold r
      rw [Nat.mod_add_mod]
    have eq (i : Nat) (hi : i<b+d+2) :
        (iter F t x).testBit i = (iter F r z).testBit i := by
      have e := congrArg (fun u : Nat => u.testBit i) m
      simpa only [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and] using e
    have a := List.all_eq_true.mp ok.2 r (List.mem_range.mpr hr)
    simp only [Bool.and_eq_true,beq_iff_eq] at a
    rw [eq b (by omega),eq (b+d) (by omega),eq (b+1) (by omega),eq (b+1+d) (by omega)]
    exact a
  have go (i : Nat) : Agree x (n-1) d (b+i) ∧ Agree x (n-1) d (b+i+1) := by
    induction i with
    | zero => exact ⟨fun t h => (pair t (by omega)).1, fun t h => (pair t (by omega)).2⟩
    | succ i ih => exact ⟨ih.2,extend ih.1 ih.2⟩
  intro j hj
  have e := (go (j-b)).1
  rw [Nat.add_sub_of_le hj] at e
  exact e

def breaksAt (d a : Nat) := History.s1200.all fun u =>
  (List.range a).any fun i => u.testBit i != u.testBit (i+d)

/-- A mismatch in every possible outer band bounds the duration of a trace. -/
theorem deadline {y t z b d p a : Nat} {w : Nat → Bool}
    (nz : y≠0) (late : 5163≤t) (start : b≤3964)
    (pos : 0<p) (ok : cert z b d p w = true) (edge : breaksAt d a = true) :
    ∃ i, i < y.log2+t-1199+d+a+1 ∧ readBit y (t+i) ≠ w (i%p) := by
  let q := y.log2+t-1199
  have mem := History.g1200.2 y nz t q late (by unfold q; omega)
  obtain ⟨i,hi,ne⟩ := List.any_eq_true.mp (List.all_eq_true.mp edge _ mem)
  rw [List.mem_range] at hi
  simp only [Nat.testBit_shiftRight,bne_iff_ne] at ne
  apply Classical.byContradiction
  intro no
  have same (j : Nat) (hj : j<q+d+a+1) : readBit (iter F t y) j = w (j%p) := by
    unfold readBit
    rw [← iter_F_add]
    exact Classical.byContradiction (fun h => no ⟨j,hj,h⟩)
  have h := repeat_from pos ok same (q+i) (by unfold q; omega) 0 (by omega)
  rw [Nat.add_assoc] at h
  exact ne h

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-- One zero at the beginning of the cycle, optionally another at offset g. -/
def cycle (g i : Nat) := decide (i≠0 ∧ i≠g)

theorem six {y t : Nat} (nz : y≠0) (late : 5163≤t) :
    ∃ i, i < y.log2+t-1108 ∧ readBit y (t+i) ≠ cycle 6 (i%6) := by
  have c : cert 434575300658408248052642070
      0 84 6 (cycle 6) = true := by decide +kernel
  have e : breaksAt 84 6 = true := by decide +kernel
  obtain ⟨i,h,r⟩ := deadline nz late (by decide) (by decide) c e
  exact ⟨i,by omega,r⟩
#print axioms six

theorem ten {y t : Nat} (nz : y≠0) (late : 5163≤t) :
    ∃ i, i < y.log2+t-1040 ∧ readBit y (t+i) ≠ cycle 10 (i%10) := by
  have c : cert 15640319818776951198926069703828083594270369153366
      0 155 10 (cycle 10) = true := by decide +kernel
  have e : breaksAt 155 3 = true := by decide +kernel
  obtain ⟨i,h,r⟩ := deadline nz late (by decide) (by decide) c e
  exact ⟨i,by omega,r⟩
#print axioms ten

theorem sixTen {y t : Nat} (nz : y≠0) (late : 5163≤t) :
    ∃ i, i < y.log2+t-869 ∧ readBit y (t+i) ≠ cycle 6 (i%16) := by
  have c : cert 1380227398481382737168258153051824028966529990200873114303830395490256702280381123012742292988656729027014286524694
      38 325 16 (cycle 6) = true := by decide +kernel
  have e : breaksAt 325 4 = true := by decide +kernel
  obtain ⟨i,h,r⟩ := deadline nz late (by decide) (by decide) c e
  exact ⟨i,by omega,r⟩
#print axioms sixTen

theorem tenSix {y t : Nat} (nz : y≠0) (late : 5163≤t) :
    ∃ i, i < y.log2+t-869 ∧ readBit y (t+i) ≠ cycle 10 (i%16) := by
  have c : cert 3854818806670333808922378082973086272773092887804560157561313882952089390215644143844576106342423012934033942217046
      38 325 16 (cycle 10) = true := by decide +kernel
  have e : breaksAt 325 4 = true := by decide +kernel
  obtain ⟨i,h,r⟩ := deadline nz late (by decide) (by decide) c e
  exact ⟨i,by omega,r⟩
#print axioms tenSix
end MixedClock
