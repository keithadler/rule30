import OuterTest
import SavingFloor
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint FiniteTransfer Continuation
namespace CountLift.Header

theorem arbitrary {r b c : Nat} (tip : b∈tips) (fit : Fits b c)
    {v : Word} (len : v.length=r+50) (legal : accept v=true) :
    ∃ Y, Y >>> (r+50)=iterR 50 c ∧ trace Y (r+50)=v ∧ SurvivesTo Y (r+50) ∧
      Batch (Basin.AtReset (r+5085) 8 Y) 869922706427835735 := by
  obtain ⟨Y,top,tr⟩ := planted (c:=c) v len
  have ok : SurvivesTo Y (r+50) := by unfold SurvivesTo; rwa [tr]
  obtain ⟨h,head,l⟩ := full tip fit top
  refine ⟨Y,top,tr,ok,?_⟩
  rw [← quota8]
  exact Basin.attain head l (survivesTo_mono (by omega) ok) 8 (by decide)

theorem floor {r c H : Nat} {w : Word} (legal : Blocks w) (len : w.length=16)
    (test : Test r c H w) : r+50<H := by
  obtain ⟨x,_,_,s⟩ := free_seed (r+28)
  let u := w++block6
  have l : u.length=22 := by unfold u;rw [List.length_append,len];rfl
  have a : Blocks u := concat legal (.six .empty)
  have p := (OddDescent.glue u a _ s (by intro e;have h := trace_length x (r+28);rw [e] at h;simp at h)).1
  obtain ⟨Y,top,tr⟩ := planted (r:=r) (c:=c) (u++trace x (r+28))
    (by rw [List.length_append,l,trace_length];omega)
  have live : SurvivesTo Y (r+50) := by unfold SurvivesTo;rwa [tr]
  apply Nat.lt_of_not_ge
  intro e
  refine test Y top ?_ (survivesTo_mono e live)
  rw [← trace_take _ 22 (r+50) (by omega),tr,← l,List.take_left]

#print axioms arbitrary
#print axioms floor
end CountLift.Header
