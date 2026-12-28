import PhaseRetreat
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins Adjacent MassFrontier HeadBand FiniteTransfer
namespace Frame80

private theorem alignLate : s100.all (fun h => [0,2,4,6].any fun d =>
    reps.any fun a => decide (iterR d h = iterR 90 a)) = true := by decide +kernel

private theorem repeatAt {a : Nat} (mem : a ∈ s100) (r : Nat) :
    iterR (8*r) a = a := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [show 8*(r+1)=8*r+8 by omega,iterR_add,ih]
    exact of_decide_eq_true (List.all_eq_true.mp cycle _ mem)

/-- A cover blocks every source of the same parity whose deep band has
settled at index b+90, even when the source starts above index b. -/
theorem settled {b T y j : Nat} (checks : Cover b T) (wide : 1209≤b)
    (le : j≤b+90) (par : j%2=b%2)
    (band : iter F (b+90-j) y >>> (b+90-1199) ∈ History.s1200) :
    ¬ SurvivesTo y (T-j) := by
  intro s
  let x := iter F (b+90-j) y
  let a := x >>> (b+90-99)
  have mem : a∈s100 := by
    have h := of_decide_eq_true (List.all_eq_true.mp History.projected _ band)
    rw [← Nat.shiftRight_add,show b+90-1199+1100=b+90-99 by omega] at h
    exact h
  obtain ⟨d,hd,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp alignLate _ mem)
  simp at hd
  obtain ⟨h,rep,e⟩ := List.any_eq_true.mp ok
  have phase : h ∈ s100 := by
    have c : reps.all (fun a => decide (a∈s100)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp c _ rep)
  obtain ⟨r,v,D,hv,lim,ban⟩ := checks d (by omega) (by omega) h rep
  let k := b+d+8*r
  have high : iter F (k+90-j) y >>> (k+90-1199) ∈ History.s1200 := by
    rw [show k+90-j=b+90-j+(d+8*r) by unfold k; omega,iter_F_add,
      show k+90-1199=b+90-1199+(d+8*r) by unfold k; omega,iter_F_shiftRight]
    exact History.stays band _
  obtain ⟨u,t,lo,hi,hu,low,surv,meet⟩ := retreat (k := k) (D := D)
    (by unfold k; omega) (by unfold k; omega) (by unfold k; omega) hv high
    (survivesTo_mono (by unfold k; omega) s)
  have eq := congrArg (fun z : Nat => z >>> (k+t-99)) meet
  rw [show k+t-99=k-99+t by unfold k; omega,iter_F_shiftRight,
    show k+t-j=b+90-j+(8*r+d+(t-90)) by unfold k; omega,iter_F_add,
    show k-99+t=b+90-99+(8*r+d+(t-90)) by unfold k; omega,iter_F_shiftRight] at eq
  change iterR t (u >>> (k-99)) = iterR (8*r+d+(t-90)) a at eq
  rw [iterR_add,iterR_add (8*r),repeatAt mem,of_decide_eq_true e,← iterR_add,
    show 90+(t-90)=t by omega] at eq
  have same := congrArg (iterR (104-t)) eq
  rw [← iterR_add,← iterR_add,show t+(104-t)=8*13 by omega,
    repeatAt hu,repeatAt phase] at same
  obtain ⟨nz,size⟩ := size_of_head (by unfold k; omega : 99≤k) hu
  exact ban u nz size same low surv
#print axioms settled
end Frame80
