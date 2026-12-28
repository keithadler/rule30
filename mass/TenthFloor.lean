import TenthGap
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint Repeat84 Continuation
open MixedClock
namespace CountLift.Header.Deep
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000


/-- Every accepted tail after a tenth ten at tick 96 can be planted. -/
theorem realize {b c r : Nat} (tip : b∈tips) (fit : Fits b c) (wide : 57≤r)
    {v : ResetCount.Word} (len : v.length=r-56) (ok : accept v=true) :
    ∃ Y : Nat, Y >>> (r+50)=iterR 50 c ∧ Y%2^102=code ∧
      Complete Y 96 ∧ trace (iter F 106 Y) (r-56)=v ∧ SurvivesTo Y (r+50) ∧
      Batch (Basin.AtReset (r+5085) 8 Y) 869922706427835735 := by
  let w := nine++block10
  have lw : w.length=106 := by decide
  have h : Blocks w := concat legal (.ten .empty)
  have ne : v≠[] := by intro e;rw [e,List.length_nil] at len;omega
  obtain ⟨Y,top,tr,s,full⟩ := arbitrary (r:=r) tip fit
    (by rw [List.length_append,lw,len];omega) (OddDescent.glue w h v ok ne).1
  have pre : trace Y 106=w := by
    rw [← trace_take _ 106 (r+50) (by omega),tr,← lw,List.take_left]
  have low : Y%2^102=code := by
    apply (code_iff Y).mpr
    rw [← trace_take _ 102 106 (by decide),pre]
    rfl
  have one : readBit Y (96+6)=true := by
    have e := congrArg (fun u : List Bool => u[102]?) pre
    rw [List.getElem?_eq_getElem (by rw [trace_length];decide),trace_getElem _ _ _ (by decide)] at e
    exact Option.some.inj e
  have z := (observations low).2.1
  have g : gap Y 96=10 := by unfold gap;rw [one];rfl
  have close := reset (survivesTo_mono (by omega) s) z
  rw [g] at close
  refine ⟨Y,top,low,⟨z,g,close⟩,?_,s,full⟩
  rw [show r+50=106+(r-56) by omega,trace_add,pre] at tr
  exact List.append_cancel_left tr

theorem tenth_floor {b c p m H : Nat} (tip : b∈tips) (fit : Fits b c) (hp : p<16)
    (cut : ∀ Y : Nat, Y >>> (index p m+50)=iterR 50 c → Y%2^102=code →
      Tenth Y (Run.span (m+1)) → ¬SurvivesTo Y H) : index p m+50<H := by
  have h := sizes hp m
  obtain ⟨x,_,_,s⟩ := free_seed (index p m-56)
  obtain ⟨Y,top,low,ten,_,live,_⟩ := realize (r:=index p m) tip fit (by omega) (trace_length x _) s
  have t : Tenth Y (Run.span (m+1)) := by
    refine ⟨0,by omega,ten,?_⟩
    intro i hi
    have g := gap_spec (survivesTo_mono (by omega) live) ten.1 i (by rw [ten.2.1];omega)
    rw [ten.2.1] at g
    rw [g]
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact Nat.lt_of_not_ge fun le => cut Y top low t (survivesTo_mono le live)

#print axioms realize
#print axioms tenth_floor
end CountLift.Header.Deep
