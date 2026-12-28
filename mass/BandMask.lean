import MarkerBand
open Ruliology.CellularAutomata
namespace HeaderOffset
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

/-- Bit d represents a possible occurrence starting at d. Seeding the
mask with the union of the first two columns handles zero padding. -/
def mask (x h : Nat) : Nat → Nat
  | 0 => x ||| (x >>> 1)
  | n+1 =>
    let a := mask x h n
    let b := a &&& (x >>> n)
    if h.testBit n then b else a ^^^ b

theorem keep {x h d : Nat} (base : (h.testBit 0 || h.testBit 1) = true)
    (n : Nat) (same : ∀ i, i<n → x.testBit (d+i)=h.testBit i)
    (two : ∀ i, i<2 → x.testBit (d+i)=h.testBit i) :
    (mask x h n).testBit d=true := by
  induction n with
  | zero =>
    rw [mask,Nat.testBit_or,Nat.testBit_shiftRight,Nat.add_comm 1 d,two 1 (by decide)]
    have t := two 0 (by decide)
    rw [Nat.add_zero] at t
    rwa [t]
  | succ n ih =>
    have a := ih (fun i hi => same i (by omega))
    have b : (mask x h n &&& (x >>> n)).testBit d=h.testBit n := by
      rw [Nat.testBit_and,a,Bool.true_and,Nat.testBit_shiftRight,Nat.add_comm n d,same n (by omega)]
    rw [mask]
    split
    · rename_i e;rw [b,e]
    rename_i e
    rw [Nat.testBit_xor,a,b,Bool.eq_false_iff.mpr e];rfl

theorem audit : MarkerBand.band.all (fun h => (h.testBit 0 || h.testBit 1) &&
    MarkerBand.band.all (fun x => decide (mask x h 18 >>> 1=0)))=true := by decide +kernel

theorem separates {x h d : Nat} (a : x∈MarkerBand.band) (b : h∈MarkerBand.band)
    (pos : 0<d) : ∃ i, i<18 ∧ x.testBit (d+i)≠h.testBit i := by
  obtain ⟨base,ok⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp audit h b)
  have e := of_decide_eq_true (List.all_eq_true.mp ok x a)
  apply Classical.byContradiction
  intro never
  have same (i : Nat) (hi : i<18) : x.testBit (d+i)=h.testBit i :=
    Classical.byContradiction (fun ne => never ⟨i,hi,ne⟩)
  have hit := keep base 18 same (fun i hi => same i (by omega))
  have miss := congrArg (fun n : Nat => n.testBit (d-1)) e
  simp only [Nat.testBit_shiftRight,show 1+(d-1)=d by omega,Nat.zero_testBit] at miss
  exact Bool.noConfusion (hit.symm.trans miss)
#print axioms separates
end HeaderOffset

theorem HeaderOffset.sharp : ∃ x∈MarkerBand.band, ∃ h∈MarkerBand.band,
    ∃ d : Nat, 0<d ∧ (x >>> d)%2^17=h%2^17 := by
  refine ⟨MarkerBand.band[15]!,?_,MarkerBand.band[4]!,?_,2333,by decide,?_⟩ <;> decide +kernel
#print axioms HeaderOffset.sharp
