import Outer100
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins HeadBand
namespace History
/-- The lower bits of the terminal row need no given prehistory. -/
theorem rewindTo (cert : List (Nat × Nat)) (x q bound : Nat)
    (good : ok (x >>> q) bound cert = true) (w : List Bool) (len : w.length = cert.length)
    (target : Nat) (a : Agree target (iter F w.length x) (q+w.length)) :
    ∃ z, trace z w.length = w ∧ iter F w.length z = target ∧
      Agree z x (q+bound) := by
  induction cert generalizing x q bound w with
  | nil =>
    have e : w = [] := List.length_eq_zero_iff.mp len
    subst w
    exact ⟨target,rfl,rfl,fun j h => a j (by simp; omega)⟩
  | cons p rest ih =>
    obtain ⟨i,k⟩ := p
    cases w with
    | nil => simp at len
    | cons b w =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      simp only [ok,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
        List.mem_range,beq_iff_eq] at good
      rw [← F_shiftRight] at good
      obtain ⟨⟨⟨lim,kind⟩,bits⟩,next⟩ := good
      rw [List.length_cons,iter_succ' F _ x,show q+(w.length+1)=q+1+w.length by omega] at a
      obtain ⟨y,ty,fy,ag⟩ := ih (F x) (q+1) i next w len a
      have f : Fac (F x) (q+1+i) k := by
        refine ⟨kind,fun j hj => ?_⟩
        have e := bits j hj
        rw [Nat.testBit_shiftRight] at e
        rw [show q+1+i+j = q+1+(i+j) by omega]
        exact e
      obtain ⟨z,bz,ez,az⟩ := pull ag f b
      refine ⟨z,?_,?_,fun j hj => az _ (by omega)⟩
      · rw [List.length_cons,trace,bz,ez,ty]
      · rw [List.length_cons,iter_succ',ez,fy]

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem closed : s1200.all (fun a => decide (R a ∈ s1200)) = true := by decide +kernel
theorem backwards : s1200.all (fun a => s1200.any (fun b =>
    decide (iterR 100 b = a))) = true := by decide +kernel
theorem projected : s1200.all (fun a => decide (a >>> 1100 ∈ s100)) = true := by decide +kernel

theorem stays {a : Nat} (mem : a∈s1200) (d : Nat) : iterR d a ∈ s1200 := by
  induction d with
  | zero => exact mem
  | succ n ih =>
    rw [iterR_succ']
    exact of_decide_eq_true (List.all_eq_true.mp closed _ ih)

theorem inverse100 {q Y : Nat} (mem : Y >>> (q+100) ∈ s1200)
    (w : List Bool) (len : w.length=100) :
    ∃ z, trace z 100=w ∧ iter F 100 z=Y ∧ z >>> (q+1100) ∈ s100 := by
  obtain ⟨b,hb,eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp backwards _ mem)
  let x := b*2^q
  have h : x >>> q = b := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.mul_div_cancel _ (Nat.pow_pos (by decide))
  have ag : Agree Y (iter F w.length x) (q+w.length) := by
    rw [len]
    have e : iter F 100 x >>> (q+100) = Y >>> (q+100) := by
      rw [iter_F_shiftRight,h]
      exact of_decide_eq_true eq
    intro i hi
    have hi' := congrArg (fun n : Nat => n.testBit (i-(q+100))) e.symm
    simpa only [Nat.testBit_shiftRight,Nat.add_sub_of_le hi] using hi'
  obtain ⟨p,_,law⟩ := List.any_eq_true.mp (List.all_eq_true.mp outer_ok _ hb)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at law
  obtain ⟨z,a,c,g⟩ := rewindTo p x q 1100 (by rw [h]; exact law.2) w
    (len.trans law.1.symm) Y ag
  rw [len] at a c
  have same : z >>> (q+1100) = x >>> (q+1100) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight]
    exact g _ (by omega)
  refine ⟨z,a,c,?_⟩
  rw [same,Nat.shiftRight_add,h]
  exact of_decide_eq_true (List.all_eq_true.mp projected _ hb)
#print axioms inverse100
end History

namespace History
theorem prescribeLate {k d Y : Nat} (wide : 1209 ≤ k)
    (lo : 90≤d) (hi : d≤100) (mem : Y >>> (k+d-1199) ∈ s1200)
    (w : List Bool) (len : w.length=d) :
    ∃ z, trace z d=w ∧ iter F d z=Y ∧ z >>> (k-99) ∈ s100 := by
  let m := 100-d
  let q := k+d-1299
  have a : q+100=k+d-1199 ∧ m+d=100 ∧ q+1100+m=k-99 := by unfold q m; omega
  obtain ⟨x,tr,meet,head⟩ := inverse100 (Y := Y) (q := q) (by rw [a.1]; exact mem)
    (List.replicate m false ++ w) (by rw [List.length_append,List.length_replicate,len,a.2.1])
  rw [← a.2.1,trace_add] at tr
  rw [← a.2.1,iter_F_add] at meet
  refine ⟨iter F m x,List.append_inj_right tr (by rw [trace_length,List.length_replicate]),meet,?_⟩
  rw [← a.2.2,iter_F_shiftRight]
  suffices h : ∀ i, iterR i (x >>> (q+1100)) ∈ s100 from h m
  intro i
  induction i with
  | zero => exact head
  | succ i ih =>
    rw [iterR_succ']
    have c : s100.all (fun a => decide (R a ∈ s100)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp c _ ih)
#print axioms prescribeLate
end History
