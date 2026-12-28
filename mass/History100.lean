import Edge1100
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
namespace History
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem plans100_ok : s1100.all (fun u => plans100.any (fun p =>
    decide (p.length = 100) && ok u 1100 p)) = true := by decide +kernel

theorem histories100 {y t : Nat} (nz : y ≠ 0) (late : 4804 ≤ t)
    (w : List Bool) (len : w.length = 100) :
    ∃ z, trace z 100 = w ∧ iter F 100 z = iter F t y := by
  let q := y.log2+(t-100)+1-1100
  have mem := g1100.2 y nz (t-100) q (by omega) (by unfold q; omega)
  have h := List.all_eq_true.mp plans100_ok _ mem
  obtain ⟨p,_,law⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at law
  obtain ⟨z,a,b,_⟩ := rewind p _ _ _ law.2 w (len.trans law.1.symm)
  rw [len] at a b
  rw [← iter_F_add,Nat.sub_add_cancel (by omega : 100 ≤ t)] at b
  exact ⟨z,a,b⟩
#print axioms histories100
end History
