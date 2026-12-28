import FiniteRun
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Frame80 MixedClock Adjacent Rule30LateTwins HeadBand
namespace FiniteRun
set_option maxHeartbeats 2000000

def Orbit (i h n Y : Nat) :=
  Y >>> (i+delay n-1199) ∈ History.s1200 ∧
  Y >>> (i+delay n-99) = iterR (delay n) h

theorem make {h i n : Nat} (head : h∈reps) (wide : 1209≤i)
    (w : List Bool) (len : i+delay n-1199≤w.length) :
    ∃ Y, Orbit i h n Y ∧ trace Y (i+delay n-1199)=w.take (i+delay n-1199) := by
  have check : reps.all (fun a => [92,94].all fun d =>
      History.s1200.any fun b => decide (b >>> 1100 = iterR d a)) = true := by decide +kernel
  have ds : delay n∈[92,94] := by unfold delay; split <;> simp
  obtain ⟨b,hb,high⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp check _ head) _ ds)
  let q := i+delay n-1199
  let x := seedOfTrace w
  let Y := Repeat84.join q (x%2^q) b
  have e : Y >>> q=b := Repeat84.drop _ _ _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  refine ⟨Y,⟨by exact e ▸ hb,?_⟩,?_⟩
  · rw [show i+delay n-99=q+1100 by unfold q; omega,Nat.shiftRight_add,e]
    exact of_decide_eq_true high
  change trace Y q=w.take q
  have low : Y%2^q=x%2^q := by rw [show Y=Repeat84.join q (x%2^q) b by rfl,Repeat84.crop,Nat.mod_mod]
  rw [(trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mpr low,
      ← trace_take x q w.length len]
  exact congrArg (List.take q) (seedOfTrace_spec w).2

theorem turn {h : Nat} (head : h∈reps) (u : Nat) : iterR (8*u) h=h := by
  have c : reps.all (fun a => decide (iterR 8 a=a)) = true := by decide +kernel
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [show 8*(u+1)=8*u+8 by omega,iterR_add,ih]
    exact of_decide_eq_true (List.all_eq_true.mp c _ head)

theorem lift {h i n Y : Nat} (head : h∈reps) (wide : 1209≤i) (orbit : Orbit i h n Y)
    {u t d : Nat} (eq : delay n+t=8*u+d) (l : 90≤d) (r : d≤98)
    (w : List Bool) (len : w.length=d) :
    ∃ x, trace x d=w ∧ iter F d x=iter F t Y ∧ x >>> (i+8*u-99)=h := by
  have band : iter F t Y >>> (i+8*u+d-1199) ∈ History.s1200 := by
    rw [show i+8*u+d-1199=i+delay n-1199+t by omega,iter_F_shiftRight]
    exact History.stays orbit.1 _
  obtain ⟨x,tr,m,mem⟩ := History.prescribeLate (k:=i+8*u) (by omega) l (by omega) band w len
  have e := congrArg (fun z : Nat => z >>> (i+8*u-99+d)) m
  change iter F d x >>> (i+8*u-99+d) = iter F t Y >>> (i+8*u-99+d) at e
  rw [iter_F_shiftRight,show i+8*u-99+d=i+delay n-99+t by omega,iter_F_shiftRight,
      orbit.2,← iterR_add,eq,iterR_add,turn head] at e
  have undo := congrArg (iterR (104-d)) e
  rw [← iterR_add,← iterR_add,show d+(104-d)=8*13 by omega,turn head] at undo
  have chk : s100.all (fun a => decide (iterR (8*13) a=a)) = true := by decide +kernel
  rw [of_decide_eq_true (List.all_eq_true.mp chk _ mem)] at undo
  exact ⟨x,tr,m,undo⟩

theorem segment {Y L t : Nat} {w : List Bool} (eq : trace Y L=w.take L)
    (a : List Bool) (b : List Bool) (len : a.length=t)
    (e : w=a++b) {H : Nat} (bound : t+H≤L) :
    trace (iter F t Y) H=b.take H := by
  have f := trace_take Y (t+H) L bound
  rw [eq,List.take_take,Nat.min_eq_left bound,e,List.take_append,len,
      List.take_of_length_le (by omega : a.length≤t+H),Nat.add_sub_cancel_left,trace_add] at f
  exact List.append_inj_right f.symm (by rw [trace_length,len])
end FiniteRun
