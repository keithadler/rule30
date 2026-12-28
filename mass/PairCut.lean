import PairTest
open Ruliology.CellularAutomata Rule30ZeroBoundary Rule30ZeroBoundary.IntegerForm
open Rule30ZeroCoastBridge Rule30PackedReconstruction MassFrontier ResetCount
namespace Endpoint
set_option maxHeartbeats 10000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 4096

def probe := (block6 ++ (block6 ++ (block6 ++ (block6 ++ (block6 ++ (block6 ++ (block6 ++ (block6 ++ (block6 ++ (block6 ++ (block6 ++ (block6 ++ (block6 ++ (block6 ++ (block6 ++ (block6 ++ (block6 ++ (block6 ++ (block6 ++ (block6 ++ (block6 ++ (block6 ++ (block6 ++ (block10 ++ (block10 ++ ([] : Word))))))))))))))))))))))))))
theorem probe_mem : probe ∈ words 158 := by
  have h : Blocks probe := .six (.six (.six (.six (.six (.six (.six (.six (.six (.six (.six (.six (.six (.six (.six (.six (.six (.six (.six (.six (.six (.six (.six (.ten (.ten .empty))))))))))))))))))))))))
  have a := complete h
  rw [show probe.length=158 by rfl] at a
  exact a

theorem scan : ParallelTrace.passes 209 (PackedHeads.offsets 159 198) deepTips
    ((acceptRestWords true 0 50).map (fun w => (probe++[false])++w))=true := by decide +kernel

theorem lastBit : ∀ b : Bool, accept (probe ++ [b])=true → b=false := by decide +kernel
theorem suffix (w : Word) : accept ((probe ++ [false]) ++ w) = acceptRest true 0 w := by rfl
theorem probe_dead {n Y : Nat} (lo : 159≤n) (hi : n≤198)
    (top : Y >>> n ∈ deepTips) (tr : trace Y 158=probe) : ¬SurvivesTo Y 209 := by
  intro s
  have head : trace Y 159=probe ++ [false] := by
    have ok : accept (trace Y (158+1))=true := survivesTo_mono (by decide) s
    have e : trace Y 159=probe++[(iter F 158 Y).testBit 0] :=
      (trace_add Y 158 1).trans (congrArg (fun l => l ++ trace (iter F 158 Y) 1) tr)
    rw [e] at ok ⊢
    rw [lastBit _ ok]
  have eq : trace Y 209=(probe++[false])++trace (iter F 159 Y) 50 := by
    rw [← head,← trace_add]
  have rest : acceptRest true 0 (trace (iter F 159 Y) 50)=true := by
    unfold SurvivesTo at s
    rw [eq,suffix] at s
    exact s
  have mem := (mem_acceptRestWords_iff _ true 0 (by decide) _).mpr ⟨trace_length _ _,rest⟩
  apply ParallelTrace.exclude scan (q:=n)
    (List.mem_map.mpr ⟨n-159,List.mem_range.mpr (by omega),by omega⟩) top
  exact List.mem_map.mpr ⟨_,mem,eq.symm⟩

theorem sharp_probe : ∃ y, y >>> 198 ∈ deepTips ∧ trace y 158=probe ∧
    SurvivesTo y 208 ∧ ¬SurvivesTo y 209 := by
  refine ⟨374964429774956697254753623483228814156639360520441884930326 + 2^198*deepTips[1]!,?_⟩
  decide +kernel
#print axioms sharp_probe

theorem window {q : Nat} (lo : 294≤q) (hi : q≤333) (b : Nat) (w : Word) :
    MissingPair q b 209 w probe := by
  rintro Y locked tr h _ x ⟨_,_,m,s⟩ _
  have z : Y.testBit 0=false := by
    have e := congrArg (fun l : Word => l.head?) tr
    change some (Y.testBit 0)=some false at e
    exact Option.some.inj e
  have zero : (iter F (2*79) x).testBit 0=false := by change (iter F 158 x).testBit 0=false; rwa [m]
  have r : SurvivesTo (iter F 158 x) 209 := (survivesTo_shift_at_even_zero x 79 209 s zero).1
  exact probe_dead (by omega) (by omega) locked.2 tr (m ▸ r)
#print axioms probe_mem
#print axioms window
end Endpoint
