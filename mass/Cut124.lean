import SwitchRepair
open Ruliology.CellularAutomata
open Rule30ZeroBoundary Rule30ZeroBoundary.IntegerForm
open Rule30ZeroCoastBridge Rule30PackedReconstruction MassFrontier
namespace Cut124

def unpack : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, a, b => (b % 2) + 2 * unpack n b ((b >>> 1) ^^^ (b ||| a))

def test (w : List Bool) : Bool :=
  let x := unpack 124 0 (pack w)
  if x >>> 121 == 6 then !(accept (trace x 138)) else !(accept (trace x 141))

def part (p : List Bool) (k : Nat) : Prop :=
  (acceptRestWords true 0 k).all (fun w => test (p ++ w)) = true
instance (p k) : Decidable (part p k) := by unfold part; infer_instance

theorem branch (p : List Bool) (k : Nat)
    (a : part (p ++ long) k) (b : part (p ++ short) (k+4)) :
    part p (k+10) := by
  simp only [part, long, short, List.append_assoc, List.cons_append, List.nil_append,
    acceptRestWords, List.all_map, List.all_append, Bool.and_eq_true, Function.comp_def] at *
  exact ⟨a,b⟩

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
theorem p0 : part ((((([false] ++ long) ++ long) ++ long) ++ long) ++ long) 73 := by
  apply branch
  all_goals apply branch
  all_goals decide +kernel
theorem p1 : part ((((([false] ++ long) ++ long) ++ long) ++ long) ++ short) 77 := by
  apply branch
  all_goals apply branch
  all_goals decide +kernel
theorem p2 : part ((((([false] ++ long) ++ long) ++ long) ++ short) ++ long) 77 := by
  apply branch
  all_goals apply branch
  all_goals decide +kernel
theorem p3 : part ((((([false] ++ long) ++ long) ++ long) ++ short) ++ short) 81 := by
  apply branch
  all_goals apply branch
  all_goals decide +kernel
theorem p4 : part ((((([false] ++ long) ++ long) ++ short) ++ long) ++ long) 77 := by
  apply branch
  all_goals apply branch
  all_goals decide +kernel
theorem p5 : part ((((([false] ++ long) ++ long) ++ short) ++ long) ++ short) 81 := by
  apply branch
  all_goals apply branch
  all_goals decide +kernel
theorem p6 : part ((((([false] ++ long) ++ long) ++ short) ++ short) ++ long) 81 := by
  apply branch
  all_goals apply branch
  all_goals decide +kernel
theorem p7 : part ((((([false] ++ long) ++ long) ++ short) ++ short) ++ short) 85 := by
  apply branch
  all_goals apply branch
  all_goals decide +kernel
theorem p8 : part ((((([false] ++ long) ++ short) ++ long) ++ long) ++ long) 77 := by
  apply branch
  all_goals apply branch
  all_goals decide +kernel
theorem p9 : part ((((([false] ++ long) ++ short) ++ long) ++ long) ++ short) 81 := by
  apply branch
  all_goals apply branch
  all_goals decide +kernel
theorem p10 : part ((((([false] ++ long) ++ short) ++ long) ++ short) ++ long) 81 := by
  apply branch
  all_goals apply branch
  all_goals decide +kernel
theorem p11 : part ((((([false] ++ long) ++ short) ++ long) ++ short) ++ short) 85 := by
  apply branch
  all_goals apply branch
  all_goals decide +kernel
theorem p12 : part ((((([false] ++ long) ++ short) ++ short) ++ long) ++ long) 81 := by
  apply branch
  all_goals apply branch
  all_goals decide +kernel
theorem p13 : part ((((([false] ++ long) ++ short) ++ short) ++ long) ++ short) 85 := by
  apply branch
  all_goals apply branch
  all_goals decide +kernel
theorem p14 : part ((((([false] ++ long) ++ short) ++ short) ++ short) ++ long) 85 := by
  apply branch
  all_goals apply branch
  all_goals decide +kernel
theorem p15 : part ((((([false] ++ long) ++ short) ++ short) ++ short) ++ short) 89 := by
  apply branch
  all_goals apply branch
  all_goals decide +kernel
theorem checked : part ([false] ++ long) 113 := by
  apply branch
  all_goals apply branch
  all_goals apply branch
  all_goals apply branch
  · exact p0
  · exact p1
  · exact p2
  · exact p3
  · exact p4
  · exact p5
  · exact p6
  · exact p7
  · exact p8
  · exact p9
  · exact p10
  · exact p11
  · exact p12
  · exact p13
  · exact p14
  · exact p15
#print axioms checked
