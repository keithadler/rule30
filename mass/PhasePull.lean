import PhaseStep
open Ruliology.CellularAutomata Rule30ZeroBoundary Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Frame80 HeadBand Rule30LateTwins MassFrontier Adjacent History
namespace PhaseStep
-- Generalize History.rewind to a target that agrees only above the moving cut.
theorem pullTo (cert : List (Nat × Nat)) (x q bound : Nat)
    (good : ok (x >>> q) bound cert = true) (w : List Bool) (len : w.length = cert.length)
    (target : Nat) (same : target >>> (q+w.length) = iter F w.length x >>> (q+w.length)) :
    ∃ z, trace z w.length = w ∧ iter F w.length z = target ∧
      Agree z x (q+bound) := by
  induction cert generalizing x q bound w with
  | nil =>
    have e : w = [] := List.length_eq_zero_iff.mp len
    subst w
    refine ⟨target,rfl,rfl,?_⟩
    intro i hi
    change target >>> q = x >>> q at same
    have h := congrArg (fun a : Nat => a.testBit (i-q)) same
    simpa only [Nat.testBit_shiftRight,Nat.add_sub_of_le (by omega : q ≤ i)] using h
  | cons p rest ih =>
    obtain ⟨i,k⟩ := p
    cases w with
    | nil => simp at len
    | cons b w =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      simp only [History.ok,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
        List.mem_range,beq_iff_eq] at good
      rw [← F_shiftRight] at good
      obtain ⟨⟨⟨lim,kind⟩,bits⟩,next⟩ := good
      obtain ⟨y,ty,fy,a⟩ := ih (F x) (q+1) i next w len (by
        rw [List.length_cons,iter_succ',show q+(w.length+1)=q+1+w.length by omega] at same
        exact same)
      have f : Fac (F x) (q+1+i) k := by
        refine ⟨kind,fun j hj => ?_⟩
        have e := bits j hj
        rw [Nat.testBit_shiftRight] at e
        rw [show q+1+i+j = q+1+(i+j) by omega]
        exact e
      obtain ⟨z,bz,ez,az⟩ := pull a f b
      refine ⟨z,?_,?_,fun j hj => az _ (by omega)⟩
      · rw [List.length_cons,trace,bz,ez,ty]
      · rw [List.length_cons,iter_succ',ez,fy]

set_option maxRecDepth 20000 in
theorem edgeFacts : s1200.all (fun u => decide (u >>> 1100 ∈ s100) &&
    s1200.any (fun w => decide (R w = u))) = true := by decide +kernel

theorem earlier {u : Nat} (m : u ∈ s1200) (n : Nat) :
    ∃ w ∈ s1200, iterR n w = u := by
  induction n with
  | zero => exact ⟨u,m,rfl⟩
  | succ n ih =>
    obtain ⟨w,mw,e⟩ := ih
    have z := ((iff_of_eq (Bool.and_eq_true _ _)).mp (List.all_eq_true.mp edgeFacts w mw)).2
    obtain ⟨v,mv,p⟩ := List.any_eq_true.mp z
    exact ⟨v,mv,by rw [iterR,of_decide_eq_true p,e]⟩

theorem stable {h : Nat} (m : h ∈ s100) (a r : Nat) :
    iterR (a+8*r) h = iterR a h := by
  have cyc := of_decide_eq_true (List.all_eq_true.mp Frame80.cycle h m)
  induction r with
  | zero => simp
  | succ r ih => rw [show a+8*(r+1)=8+(a+8*r) by omega,iterR_add,cyc,ih]

set_option maxHeartbeats 1500000 in
theorem back {y k d r : Nat} (big : 1210 ≤ k) (step : 8*r ≤ d)
    (range : 90 ≤ d ∧ d ≤ 98) (band : y >>> (k+8*r-1199) ∈ s1200)
    (w : List Bool) (len : w.length=d) :
    ∃ z, trace z d = w ∧ iter F d z = iter F (d-8*r) y ∧
      z >>> (k-99) = y >>> (k+8*r-99) := by
  let m := 100-d
  let q := k-1199-m
  obtain ⟨u,mu,eq⟩ := earlier band (m+8*r)
  let x := u <<< q
  have hx : x >>> q = u := by simp [x]
  have chk := List.all_eq_true.mp outer_ok _ mu
  obtain ⟨p,_,okp⟩ := List.any_eq_true.mp chk
  simp only [Bool.and_eq_true,decide_eq_true_eq] at okp
  let a := List.replicate m false ++ w
  have la : a.length=100 := by simp only [a,List.length_append,List.length_replicate,len]; unfold m; omega
  have fit : iter F (d-8*r) y >>> (q+a.length) = iter F a.length x >>> (q+a.length) := by
    rw [iter_F_shiftRight,hx,la]
    conv => lhs; rw [show q+100=(k+8*r-1199)+(d-8*r) by unfold q m; omega,iter_F_shiftRight]
    rw [← eq,← iterR_add,show m+8*r+(d-8*r)=100 by unfold m; omega]
  obtain ⟨v,tr,meet,agree⟩ := pullTo p x q 1100 (by rw [hx]; exact okp.2)
    a (la.trans okp.1.symm) _ fit
  rw [la,show 100=m+d by unfold m; omega,trace_add] at tr
  rw [la,show 100=m+d by unfold m; omega,iter_F_add] at meet
  refine ⟨iter F m v,List.append_inj_right tr (by rw [trace_length,List.length_replicate]),meet,?_⟩
  have high : v >>> (q+1100) = u >>> 1100 := by
    rw [← hx,← Nat.shiftRight_add]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight]
    exact agree _ (by omega)
  have mem := of_decide_eq_true ((iff_of_eq (Bool.and_eq_true _ _)).mp (List.all_eq_true.mp edgeFacts _ mu)).1
  rw [show k-99=q+1100+m by unfold q m; omega,iter_F_shiftRight,high,
      show k+8*r-99=k+8*r-1199+1100 by omega,Nat.shiftRight_add,← eq,iterR_shiftRight,stable mem]

#print axioms back
end PhaseStep
