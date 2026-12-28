import MarkerCheck
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier Endpoint Repeat84 Continuation Frame80
namespace MarkerLift
set_option maxHeartbeats 4000000

/-- Every legal remaining word, including mixed histories, is realized by an
actual Gate row with the prescribed ten starts at ticks 24 and 34. -/
theorem realize {p m b : Nat} (hp : p<16) (tip : b∈tips)
    {w : List Bool} (len : w.length=free p m) (ok : accept w=true) :
    ∃ V, Gate (width p m) b V ∧ SurvivesTo V (24+width p m) ∧
      trace (iter F 50 V) (free p m)=w ∧
      readBit V 24=false ∧ MixedClock.gap V 24=10 ∧
      readBit V 34=false ∧ MixedClock.gap V 34=10 ∧ readBit V 44=false := by
  have h := bounds p m hp
  obtain ⟨head,tr,rest⟩ := construct (b:=b) hp len
  obtain ⟨V,g,pre,meet⟩ := prescribe (by omega) tip head (WaveReturn.sixes 4) rfl
  have low : 0<free p m := by have := span p m hp;omega
  have pos := JointThird.positions (i:=0) tr
  have zero : readBit (row p m b w) 20=false := by
    have e : (trace (row p m b w) 26)[20]?=some (readBit (row p m b w) 20) := by
      rw [List.getElem?_eq_getElem (by rw [trace_length];decide),trace_getElem _ _ _ (by decide)];rfl
    rw [tr] at e
    exact (Option.some.inj e.symm)
  refine ⟨V,g,?_,?_,?_⟩
  · have ne : w≠[] := by intro e; rw [e,List.length_nil] at len;omega
    have sub := OddDescent.glue _ fixedWord_valid.1 _ ok ne
    unfold SurvivesTo
    rw [trace_add,pre,meet]
    have eq : trace (row p m b w) (width p m)=fixedWord++w := by
      rw [← (span p m hp).1,trace_add,tr,rest]
    rw [eq]
    exact (OddDescent.glue _ (WaveReturn.blocks 4) _ sub.1 sub.2).1
  · rw [show 50=24+26 by decide,iter_F_add,meet,rest]
  · have read (i : Nat) : readBit V (24+i)=readBit (row p m b w) i := by
      rw [← MixedClock.reading,meet]
    have gap (i : Nat) : MixedClock.gap V (24+i)=MixedClock.gap (row p m b w) i := by
      unfold MixedClock.gap;rw [Nat.add_assoc,read]
    exact ⟨(read 0).trans pos.2.1,(gap 0).trans pos.2.2.1,
      (read 10).trans pos.2.2.2.1,(gap 10).trans pos.2.2.2.2,(read 20).trans zero⟩

theorem floor {p m b H : Nat} (hp : p<16) (test : Reject p m b H) :
    free p m < H := by
  let n := free p m
  have size : 337≤width p m := by have := bounds p m hp;omega
  have low : 11≤n := by unfold n free;omega
  obtain ⟨w,hw,len,_⟩ := fill_even (n:=2*(n+11)) (by omega) (by omega)
  let v := block10 ++ (w++[false])
  have lenv : v.length=10+(2*(n+11)+1) := by
    unfold v;rw [List.length_append,List.length_append,len];rfl
  let T := seedOfTrace v
  have tr : trace T v.length=v := (seedOfTrace_spec v).2
  have good : SurvivesTo T v.length := by
    unfold SurvivesTo
    rw [tr,show v=(block10++w)++[false] by unfold v;rw [List.append_assoc]]
    exact (OddDescent.glue _ (.ten hw) _ (by decide) (by decide)).1
  obtain ⟨head,fixed,rest⟩ := construct (b:=b) hp (trace_length T (free p m))
  let Z := row p m b (trace T n)
  let Y := iter F 26 Z
  have past : trace Y n=trace T n := rest
  have first : trace Y 10=block10 := by
    rw [← trace_take Y 10 n (by omega),past,trace_take _ _ _ (by omega),
      ← trace_take T 10 v.length (by omega),tr]
    unfold v
    rw [List.take_append,show block10.length=10 by rfl,Nat.sub_self,List.take_zero,
      List.append_nil,List.take_of_length_le (by decide : block10.length≤10)]
  have live : SurvivesTo Y n := by
    unfold SurvivesTo
    rw [past]
    exact survivesTo_mono (by omega) good
  have ten : FirstTen.NextTen Y (run (m+1)) := by
    have t : FirstTen.NextTen Y 7 := by
      apply FixedFifth.locate (survivesTo_mono (by unfold n free;omega) live)
        (ResetCount.startZero (by omega) live)
      refine ⟨6,by decide,?_⟩
      have e : (trace Y 10)[6]?=some (readBit Y 6) := by
        rw [List.getElem?_eq_getElem (by rw [trace_length];decide),trace_getElem _ _ _ (by decide)];rfl
      rw [first] at e
      have a : readBit Y 6=true := Option.some.inj e.symm
      rw [a];decide
    obtain ⟨j,l,z,g,c⟩ := t
    exact ⟨j,by unfold run;omega,z,g,c⟩
  exact Nat.lt_of_not_ge (fun le => test Z head fixed ten (survivesTo_mono le live))
#print axioms realize
#print axioms floor
end MarkerLift
