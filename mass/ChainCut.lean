import ForkScreen
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Adjacent MixedClock
namespace Frame80
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def meet8 (x z d : Nat) := iter F (d+8) x = iter F d z

theorem later8 {x z d : Nat} (m : meet8 x z d) {e : Nat} (l : d≤e) :
    meet8 x z e := by
  unfold meet8 at *
  rw [show e+8=d+8+(e-d) by omega,iter_F_add,m,← iter_F_add,Nat.add_sub_of_le l]

private theorem cases_ok : (acceptedWords 24).all (fun u =>
    (acceptedWords 16).all fun v => (List.range 11).all fun n =>
      decide (u.take n=v.take n → u[n]?≠v[n]? → 2≤n →
        ¬(∀ i ∈ List.range 7, u[n-2+i+8]?=v[n-2+i]?))) = true := by decide +kernel

theorem cut8 {x z r d : Nat} (lo : 12≤r) (hx : SurvivesTo x (r+24))
    (hz : SurvivesTo z (r+16)) (diff : SplitAt x z r) (meet : meet8 x z d) :
    r≤d+1 := by
  apply Classical.byContradiction
  intro bad
  have wave := (inward_distinction_wavefront_and_first_trace_diff x z r diff.1 diff.2).2
  have ne : readBit x r ≠ readBit z r := by
    have flip : readBit x r = (!readBit z r) := wave.2
    rw [flip]; cases readBit z r <;> decide
  have eq (i : Nat) (lt : i<r) : readBit x i=readBit z i :=
    Repeat84.read_congr diff.1 i lt
  have even : r%2=0 := by
    by_cases h : r%2=0
    · exact h
    exact False.elim (ne ((odd_read (by omega) (survivesTo_mono (by omega) hx)).trans
      (odd_read (by omega) (survivesTo_mono (by omega) hz)).symm))
  obtain ⟨t,l,h,zero⟩ := nearby (r-10) (survivesTo_mono (by omega) hx)
  have zero' := (eq t (by omega)).symm.trans zero
  have par : t%2=0 := by
    by_cases e : t%2=0
    · exact e
    have w := odd_read (h:=t) (by omega) (survivesTo_mono (by omega) hx)
    rw [zero] at w; contradiction
  have a := survivesTo_shift_at_even_zero x (t/2) 24 (survivesTo_mono (by omega) hx)
  have b := survivesTo_shift_at_even_zero z (t/2) 16 (survivesTo_mono (by omega) hz)
  rw [show 2*(t/2)=t by omega] at a b
  have c := List.all_eq_true.mp cases_ok _ ((mem_acceptedWords_iff _ _).mpr
    ⟨trace_length _ _,(a zero).1⟩)
  have f := List.all_eq_true.mp c _ ((mem_acceptedWords_iff _ _).mpr
    ⟨trace_length _ _,(b zero').1⟩)
  have check := of_decide_eq_true (List.all_eq_true.mp f (r-t) (List.mem_range.mpr (by omega)))
  apply check _ _ (by omega)
  · intro i hi
    rw [List.mem_range] at hi
    have m := later8 meet (show d≤t+(r-t-2+i) by omega)
    rw [List.getElem?_eq_getElem (by rw [trace_length]; omega),
        List.getElem?_eq_getElem (by rw [trace_length]; omega),
        trace_getElem _ _ _ (by omega),trace_getElem _ _ _ (by omega),
        ← iter_F_add,← iter_F_add,← Nat.add_assoc,m]
  · rw [trace_take _ _ _ (by omega),trace_take _ _ _ (by omega)]
    apply List.ext_getElem
    · simp [trace_length]
    intro j hj _
    rw [trace_length] at hj
    rw [trace_getElem _ _ _ hj,trace_getElem _ _ _ hj,← iter_F_add,← iter_F_add]
    exact eq _ (by omega)
  · rw [List.getElem?_eq_getElem (by rw [trace_length]; omega),
        List.getElem?_eq_getElem (by rw [trace_length]; omega),
        trace_getElem _ _ _ (by omega),trace_getElem _ _ _ (by omega),
        ← iter_F_add,← iter_F_add,Nat.add_sub_of_le (by omega)]
    exact fun h => ne (Option.some.inj h)
#print axioms cut8
end Frame80

namespace Frame80
/-- No shift by eight that is already synchronized at the usual
106/98 comparison can supply any final bit of the chain. -/
theorem link_break {x z r : Nat} (lo : 100≤r) (hx : SurvivesTo x (r+24))
    (hz : SurvivesTo z (r+16)) (sync : iter F 106 x=iter F 98 z) :
    ¬SplitAt x z r := by
  intro e
  have := cut8 (by omega) hx hz e (d:=98) sync
  omega
#print axioms link_break
end Frame80
