import ThirdGap
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint Repeat84 Continuation
open MixedClock
namespace CountLift.Header
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

def horizon (r a : Nat) : Nat → Nat
  | 0 => a
  | n+1 => r+3872+2*horizon r a n

theorem exact_horizon (r a n : Nat) :
    horizon r a n + (r+3872) = 2^n*(a+(r+3872)) := by
  induction n with
  | zero => simp [horizon]
  | succ n ih =>
    rw [horizon,Nat.pow_succ',Nat.mul_assoc,← ih]
    omega

def Events (Y a H : Nat) := (List.range (H-10)).filter fun j =>
  decide (a≤j ∧ readBit Y j=false ∧ gap Y j=10 ∧ readBit Y (j+10)=false)

theorem count_after {r b c Y a n : Nat} (tip : b∈tips) (fit : Fits b c)
    (top : Y >>> (r+50)=iterR 50 c) (live : SurvivesTo Y (horizon r a n)) :
    n≤(Events Y a (horizon r a n)).length := by
  induction n with
  | zero => omega
  | succ n ih =>
    have le : a≤horizon r a n := by
      have mul := Nat.mul_le_mul_right (a+(r+3872)) (Nat.one_le_pow n 2 (by decide))
      rw [← exact_horizon,Nat.one_mul] at mul
      omega
    rw [horizon] at live ⊢
    have prev := ih (survivesTo_mono (by omega) live)
    obtain ⟨j,l,h,z,g,t⟩ := ten_window tip fit top live
    let d := horizon r a n-10
    let f := fun i => decide (a≤i ∧ readBit Y i=false ∧ gap Y i=10 ∧ readBit Y (i+10)=false)
    let k := r+3872+2*horizon r a n-10-d
    let w := ((List.range k).map (d + ·)).filter f
    have mem : j∈w := by
      refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨j-d,List.mem_range.mpr ?_,?_⟩,
        decide_eq_true ⟨by omega,z,g,t⟩⟩ <;> simp only [k,d] <;> omega
    have pos := List.length_pos_of_mem mem
    have eq : Events Y a (r+3872+2*horizon r a n)=Events Y a (horizon r a n)++w := by
      unfold Events
      rw [show r+3872+2*horizon r a n-10=d+k by unfold k d;omega,List.range_add,List.filter_append]
    rw [eq,List.length_append]
    omega

theorem sparse_fails {r b c Y a n : Nat} (tip : b∈tips) (fit : Fits b c)
    (top : Y >>> (r+50)=iterR 50 c) (few : (Events Y a (horizon r a (n+1))).length≤n) :
    ¬SurvivesTo Y (horizon r a (n+1)) :=
  fun live => Nat.not_succ_le_self n (Nat.le_trans (count_after tip fit top live) few)
#print axioms exact_horizon
#print axioms sparse_fails
end CountLift.Header
