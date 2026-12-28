import OuterBits
import WaveMixed
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier Adjacent Frame80 Endpoint FiniteTransfer Continuation
open ParallelTrace PackedHeads Repeat84 WaveReturn
namespace CountLift.Header.Run
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 8192
def heads := (MarkerBand.band.filter fun c =>
  tips.any fun b => decide (c >>> 640 = marker b)).map (iterR 66)

theorem member {b c : Nat} (tip : b∈tips) (fit : Fits b c) : iterR 66 c∈heads := by
  apply List.mem_map.mpr
  exact ⟨c,List.mem_filter.mpr ⟨fit.1,List.any_eq_true.mpr ⟨b,tip,decide_eq_true fit.2⟩⟩,rfl⟩
def check (H a b : Nat) (p : List Bool) (n : Nat) :=
  passes H (offsets a b) heads ((acceptRestWords true 0 n).map (fun v => p ++ v))
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
def Absent (H a b : Nat) (p : List Bool) (n : Nat) : Prop :=
  ∀ y q : Nat, a≤q → q≤b → y >>> q ∈ heads →
    ∀ w ∈ acceptRestWords true 0 n, trace y H ≠ p++w

theorem certified {H a b p n} (test : check H a b p n = true) :
    Absent H a b p n := by
  intro y q lo hi head w mem eq
  apply ParallelTrace.exclude test (q:=q)
    (List.mem_map.mpr ⟨q-a,List.mem_range.mpr (by omega),by omega⟩) head
  exact List.mem_map.mpr ⟨_,mem,eq.symm⟩

theorem branch {H a b} (p : List Bool) (n : Nat)
    (x : Absent H a b (p++long) n) (z : Absent H a b (p++short) (n+4)) :
    Absent H a b p (n+10) := by
  intro y q lo hi head w mem
  specialize x y q lo hi head
  specialize z y q lo hi head
  have blocks : acceptRestWords true 0 (n+10) =
      (acceptRestWords true 0 n).map (fun v => long++v) ++
      (acceptRestWords true 0 (n+4)).map (fun v => short++v) := by
    simp only [acceptRestWords,List.map_append,List.map_map,Function.comp_def,
      long,short,List.cons_append,List.nil_append]
  rw [blocks,List.mem_append,List.mem_map,List.mem_map] at mem
  rcases mem with ⟨v,hv,rfl⟩|⟨v,hv,rfl⟩
  · simpa only [List.append_assoc] using x v hv
  · simpa only [List.append_assoc] using z v hv




theorem base : Absent 150 116 131 pre79 71 := by
  apply branch



  all_goals exact certified (by decide +kernel)

theorem bounded {q y : Nat} (lo : 116≤q) (hi : q≤131) (head : y >>> q ∈ heads)
    (same : ∀ i, i<79 → readBit y i=clock i) : ¬SurvivesTo y 150 := by
  intro live
  have pre : trace y 79=pre79 := by
    unfold pre79
    apply List.ext_getElem
    · rw [trace_length,trace_length]
    intro i h _
    rw [trace_length] at h
    rw [trace_getElem _ _ _ h,trace_getElem _ _ _ h]
    exact (same i h).trans (wave84 i (by omega)).symm
  have e : trace y 150=pre79++trace (iter F 79 y) 71 := by rw [← pre,← trace_add]
  have rest : acceptRest true 0 (trace (iter F 79 y) 71) = true := by
    unfold SurvivesTo at live
    rw [e] at live
    exact live
  have mem := (mem_acceptRestWords_iff _ true 0 (by decide) _).mpr
    ⟨trace_length _ _,rest⟩
  exact base y q lo hi head _ mem e
#print axioms bounded
end CountLift.Header.Run
