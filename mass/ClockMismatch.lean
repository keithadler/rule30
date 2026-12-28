import FifthBand
import FifthFloor
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier MixedClock
namespace Continuation
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 8192

/-- A clock word forces each spatial bit in the interior to match a
specific phase of the finite inverse row, including the first period. -/
theorem phase_bit {x n d p b z : Nat} {w : Nat → Bool}
    (pos : 0<p) (periodic : 0<d) (ok : cert z b d p w=true)
    (same : ∀ i, i<n → readBit x i=w (i%p)) (long : b+d≤n)
    (i : Nat) (base : b≤i) (h : i+1<n) :
    x.testBit i=z.testBit (b+(i-b)%d) := by
  have rep := repeat_from pos ok same
  have low : x%2^(b+d)=z%2^(b+d) := by
    apply (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mp
    apply List.ext_getElem
    · simp [trace_length]
    intro j hj _
    rw [trace_length] at hj
    have e := trace_getElem z _ _ (by omega : j<b+d+2+p)
    simp only [cert,Bool.and_eq_true,decide_eq_true_eq] at ok
    simp only [ok.1,List.getElem_map,List.getElem_range] at e
    rw [trace_getElem _ _ _ hj,trace_getElem _ _ _ hj]
    exact (same j (by omega)).trans e
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases l : i<b+d
    · rw [Nat.mod_eq_of_lt (by omega : i-b<d),Nat.add_sub_of_le base]
      have g := congrArg (fun u : Nat => u.testBit i) low
      simpa only [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and] using g
    have r := rep (i-d) (by omega) 0 (by omega)
    rw [Nat.sub_add_cancel (by omega : d≤i)] at r
    change x.testBit (i-d)=x.testBit i at r
    rw [← r,ih (i-d) (by omega) (by omega) (by omega),
      show i-d-b=i-b-d by omega,← Nat.mod_eq_sub_mod (by omega : d≤i-b)]

def mismatch (z b d k : Nat) := FifthBand.band.all fun c =>
  (List.range d).all fun r => (List.range k).any fun j =>
    c.testBit j != z.testBit (b+(r+j)%d)

theorem break_clock {y t q z b d p k : Nat} {w : Nat → Bool}
    (head : iter F t y >>> q∈FifthBand.band) (large : b+d≤q)
    (pos : 0<p) (periodic : 0<d) (ok : cert z b d p w=true)
    (diff : mismatch z b d k=true) :
    ∃ i, i<q+k+1 ∧ readBit y (t+i)≠w (i%p) := by
  have h := List.all_eq_true.mp diff _ head
  obtain ⟨j,sm,ne⟩ := List.any_eq_true.mp (List.all_eq_true.mp h ((q-b)%d)
    (List.mem_range.mpr (Nat.mod_lt _ periodic)))
  rw [List.mem_range] at sm
  simp only [Nat.testBit_shiftRight,bne_iff_ne,Nat.mod_add_mod] at ne
  apply Classical.byContradiction
  intro no
  have same (i : Nat) (l : i<q+k+1) : readBit (iter F t y) i=w (i%p) := by
    rw [reading]
    exact Classical.byContradiction (fun e => no ⟨i,l,e⟩)
  have g := phase_bit pos periodic ok same (by omega) (q+j) (by omega) (by omega)
  rw [show q+j-b=q-b+j by omega] at g
  exact ne g

theorem sixes {y t q : Nat} (head : iter F t y >>> q∈FifthBand.band) (large : 363≤q) :
    ∃ i, i<q+12 ∧ readBit y (t+i)≠MixedClock.cycle 6 (i%6) := by
  have c : cert 434575300658408248052642070 0 84 6 (MixedClock.cycle 6)=true := by decide +kernel
  exact break_clock (k:=11) head (by omega) (by decide) (by decide) c (by decide +kernel)
#print axioms sixes

theorem tens {y t q : Nat} (head : iter F t y >>> q∈FifthBand.band) (large : 363≤q) :
    ∃ i, i<q+15 ∧ readBit y (t+i)≠MixedClock.cycle 10 (i%10) := by
  have c : cert 15640319818776951198926069703828083594270369153366 0 155 10 (MixedClock.cycle 10)=true := by decide +kernel
  exact break_clock (k:=14) head (by omega) (by decide) (by decide) c (by decide +kernel)
#print axioms tens

theorem sixTen {y t q : Nat} (head : iter F t y >>> q∈FifthBand.band) (large : 363≤q) :
    ∃ i, i<q+14 ∧ readBit y (t+i)≠MixedClock.cycle 6 (i%16) := by
  have c : cert 1380227398481382737168258153051824028966529990200873114303830395490256702280381123012742292988656729027014286524694 38 325 16 (MixedClock.cycle 6)=true := by decide +kernel
  exact break_clock (k:=13) head (by omega) (by decide) (by decide) c (by decide +kernel)
#print axioms sixTen

theorem tenSix {y t q : Nat} (head : iter F t y >>> q∈FifthBand.band) (large : 363≤q) :
    ∃ i, i<q+13 ∧ readBit y (t+i)≠MixedClock.cycle 10 (i%16) := by
  have c : cert 3854818806670333808922378082973086272773092887804560157561313882952089390215644143844576106342423012934033942217046 38 325 16 (MixedClock.cycle 10)=true := by decide +kernel
  exact break_clock (k:=12) head (by omega) (by decide) (by decide) c (by decide +kernel)
#print axioms tenSix
end Continuation
