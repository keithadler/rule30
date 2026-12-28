import History
import Band500
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
namespace History
set_option maxRecDepth 10000 in
theorem routes_ok : s500.all (fun u => routes.any (fun p =>
    decide (p.length = 44) && ok u 500 p)) = true := by decide +kernel

theorem histories44 {y t : Nat} (nz : y ≠ 0) (late : 1921 ≤ t)
    (w : List Bool) (len : w.length = 44) :
    ∃ z, trace z 44 = w ∧ iter F 44 z = iter F t y := by
  let q := y.log2+(t-44)+1-500
  have mem := g500.2 y nz (t-44) q (by omega) (by unfold q; omega)
  have h := List.all_eq_true.mp routes_ok _ mem
  obtain ⟨p,_,law⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at law
  obtain ⟨z,a,b,_⟩ := rewind p _ _ _ law.2 w (len.trans law.1.symm)
  rw [len] at a b
  rw [← iter_F_add,Nat.sub_add_cancel (by omega : 44 ≤ t)] at b
  exact ⟨z,a,b⟩
#print axioms histories44
end History
