import PhaseWitness
import ParallelTrace
import PhaseInduction
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Frame80 ParallelTrace
namespace PackedHeads
def offsets (a b : Nat) := (List.range (b-a+1)).map (fun i => a+i)
def check (H a b : Nat) (p : List Bool) (n : Nat) :=
  passes H (offsets a b) reps ((acceptRestWords true 0 n).map (fun v => p ++ v))
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
def Absent (H a b : Nat) (p : List Bool) (n : Nat) : Prop :=
  ∀ y q : Nat, a≤q → q≤b → y >>> q ∈ reps →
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



theorem clear {H a b k h : Nat} (time : 75≤H)
    (test : Absent H a b pre (H-75))
    (lo : a≤k-99) (hi : k-99≤b) (rep : h∈reps) : ClearAt k h code H := by
  intro y _ _ head low live
  have init : trace y 75 = pre := by
    have e : trace y 80 = trace code 80 :=
      (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mpr low
    rw [← trace_take y 75 80 (by decide),e]
    decide +kernel
  have eq : trace y H = pre ++ trace (iter F 75 y) (H-75) := by
    rw [← init,← trace_add,show 75+(H-75)=H by omega]
  have rest : acceptRest true 0 (trace (iter F 75 y) (H-75)) = true := by
    unfold SurvivesTo at live
    rw [eq] at live
    exact live
  have mem := (mem_acceptRestWords_iff _ true 0 (by decide) _).mpr
    ⟨trace_length _ _,rest⟩
  exact test y (k-99) lo hi (by rw [head]; exact rep) _ mem eq
end PackedHeads
