import FifthGap
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint WaveReturn Repeat84
namespace SixMerge
set_option maxRecDepth 60000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 4096

def marker := sixes 489 ++ block10

theorem marked {U c : Nat} (late : 2940<c) (t : trace U 2944=marker) :
    FirstTen.NextTen U c := by
  have bits : marker[2934]?=some false ∧ marker[2940]?=some true := by decide +kernel
  have get (i : Nat) (h : i<2944) : marker[i]?=some (readBit U i) := by
    rw [← t,List.getElem?_eq_getElem (by rw [trace_length];omega),trace_getElem _ _ _ h]
    rfl
  rw [get _ (by decide),get _ (by decide),Option.some.injEq,Option.some.injEq] at bits
  refine ⟨2934,late,bits.1,by unfold MixedClock.gap;rw [show 2934+6=2940 by decide,bits.2];rfl,?_⟩
  have eq : trace U 2940=trace (rep wave 35 0) 2940 := by
    rw [← trace_take U 2940 2944 (by decide),t]
    decide +kernel
  have low := (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mp eq
  intro i hi
  exact (read_congr low i hi).trans (wave_read 34 0 i hi)

/-- Even the fifth-gap restriction leaves survivors through the entire free region. -/
theorem witness {q b c : Nat} (wide : 3153≤q) (tip : b∈tips) (late : 2940<c) :
    ∃ U, Six q b U ∧ FirstTen.NextTen U c ∧ SurvivesTo U (q-208) := by
  let n := q-3152
  obtain ⟨w,hw,len,_⟩ := fill_even (n:=2*(n+11)) (by omega) (by omega)
  let t := w++[false]
  have s : SurvivesTo (seedOfTrace t) t.length := by
    unfold SurvivesTo
    rw [(seedOfTrace_spec t).2]
    exact (OddDescent.glue _ hw [false] (by decide) (by decide)).1
  let u := trace (seedOfTrace t) n
  have l : u.length=n := trace_length _ _
  have good : accept u=true := survivesTo_mono (by unfold t;rw [List.length_append];omega) s
  have ne : u≠[] := by intro e;rw [e,List.length_nil] at l;unfold n at l;omega
  have size : (block10++u).length=10+n := by rw [List.length_append,l];rfl
  obtain ⟨U,six,tr⟩ := plant (by omega : 3142≤q) tip (block10++u)
    (by rw [size];unfold n;omega)
  rw [size,← List.append_assoc,show 2934+(10+n)=2944+n by omega] at tr
  have first : trace U 2944=marker := by
    have g := congrArg (List.take 2944) tr
    change (trace U (2944+n)).take 2944=(marker++u).take 2944 at g
    rw [trace_take _ _ _ (by omega),List.take_append,show marker.length=2944 by decide +kernel,
      Nat.sub_self,List.take_zero,List.append_nil,List.take_of_length_le
        (by decide +kernel : marker.length≤2944)] at g
    exact g
  refine ⟨U,six,marked late first,?_⟩
  unfold SurvivesTo
  rw [show q-208=2944+n by unfold n;omega,tr]
  exact (OddDescent.glue _ (Odd80.combine (blocks 489) (.ten .empty)) _ good ne).1

theorem fifth_floor {p m b H : Nat} (hp : p<16) (tip : b∈tips)
    (exclude : Excluded p m b H) : target p m-208<H := by
  have big : 4000≤WaveReturn.start (m+1) := by
    unfold WaveReturn.start
    simp only [show (2:Nat)^85=38685626227668133590597632 by decide];omega
  have e := target_spec p m hp
  obtain ⟨U,s,g,h⟩ := witness (by omega : 3153≤target p m) tip
    (by omega : 2940<WaveReturn.start (m+1))
  exact Nat.lt_of_not_ge (fun l => exclude U s g (survivesTo_mono l h))
#print axioms marked
#print axioms witness
#print axioms fifth_floor
end SixMerge
