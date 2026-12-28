import Rescue

/-! Certificate for an entire constant-minimum interval.
Only the first horizon needs a search. At equal mass the later lists
are obtained by filtering the very same integer seeds. -/

open Ruliology.CellularAutomata.Rule30ZeroCoastBridge
namespace MassFrontier.Plateau

def pool : List Nat := [
  793529923180978236193646670102,
  3258683745119620012336052404566,
  148978366434744761789452353878,
  20290708049760378067263390038,
  343533199256979670105602359638,
  871680261646910262683015020886,
  2654468869608816557330812141910,
  42813888358306443700074217814]

def classified (w : List Bool) : Bool :=
  decide (38 < weight 102 0 (pack w)) ||
    decide (w ∈ pool.map (fun y => trace y 102))

def part (p : List Bool) (k : Nat) : Prop :=
  ((acceptRestWords true 0 k).all (fun w => classified (p ++ w))) = true

instance (p k) : Decidable (part p k) := by unfold part; infer_instance

theorem split_part (p : List Bool) (k : Nat)
    (a : part (p ++ long) k) (b : part (p ++ short) (k+4)) :
    part p (k+10) := by
  simp only [part, long, short, List.append_assoc, List.cons_append, List.nil_append,
    acceptRestWords, List.all_map, List.all_append, Bool.and_eq_true, Function.comp_def] at *
  exact ⟨a,b⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
theorem covered : (acceptedWords 102).all classified = true := by
  simp only [acceptedWords, List.all_map, Function.comp_def]
  change part [false] 101
  apply split_part
  all_goals apply split_part
  all_goals apply split_part
  all_goals apply split_part
  all_goals apply split_part
  all_goals decide +kernel
