import History
import Band1200
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins HeadBand
namespace History
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem outer_ok : s1200.all (fun u => outerPaths.any (fun p =>
    decide (p.length = 100) && ok u 1100 p)) = true := by decide +kernel

/-- Prescribe a history without changing the outer hundred cells. -/
theorem outer100 {y t : Nat} (nz : y ≠ 0) (late : 5263 ≤ t)
    (w : List Bool) (len : w.length = 100) :
    ∃ z, trace z 100 = w ∧ iter F 100 z = iter F t y ∧
      z >>> (y.log2+(t-100)+1-100) = iter F (t-100) y >>> (y.log2+(t-100)+1-100) := by
  let q := y.log2+(t-100)+1-1200
  have mem := g1200.2 y nz (t-100) q (by omega) (by unfold q; omega)
  have h := List.all_eq_true.mp outer_ok _ mem
  obtain ⟨p,_,law⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at law
  obtain ⟨z,a,b,c⟩ := rewind p _ _ _ law.2 w (len.trans law.1.symm)
  rw [len] at a b
  rw [← iter_F_add,Nat.sub_add_cancel (by omega : 100 ≤ t)] at b
  refine ⟨z,a,b,?_⟩
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight]
  exact c _ (by unfold q; omega)

theorem prescribe {y t d k : Nat} (nz : y ≠ 0) (late : 5263 ≤ t)
    (size : y.log2+t = k+d) (bound : d≤100) (w : List Bool) (len : w.length=d) :
    ∃ z, trace z d = w ∧ iter F d z = iter F t y ∧
      z >>> (k-99) = iter F (k-y.log2) y >>> (k-99) := by
  let m := 100-d
  have pad : m+d=100 := by unfold m; omega
  obtain ⟨u,tr,eq,top⟩ := outer100 nz late (List.replicate m false ++ w)
    (by rw [List.length_append,List.length_replicate,len,pad])
  rw [← pad,trace_add] at tr
  rw [← pad,iter_F_add] at eq
  refine ⟨iter F m u,List.append_inj_right tr (by rw [trace_length,List.length_replicate]),eq,?_⟩
  rw [show k-y.log2=t-100+m by omega,iter_F_add,
    show k-99=y.log2+(t-100)+1-100+m by omega,iter_F_shiftRight,iter_F_shiftRight,top]
#print axioms prescribe
end History
