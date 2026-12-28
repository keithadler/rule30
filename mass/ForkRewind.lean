import GapSpatial
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins Adjacent MassFrontier HeadBand MixedClock
namespace Frame80

theorem atReset {y t : Nat} (live : Immortal y) (z : readBit y t=false) :
    t%2=0 ∧ Immortal (iter F t y) := by
  have even : t%2=0 := by
    by_cases e : t%2=0
    · exact e
    have a := odd_read (h:=t) (by omega) (live _)
    rw [z] at a
    contradiction
  refine ⟨even,fun H => ?_⟩
  have ok := survivesTo_shift_at_even_zero y (t/2) (H+1) (live _)
  rw [show 2*(t/2)=t by omega] at ok
  exact survivesTo_mono (by omega) (ok z).1

private theorem turn {h : Nat} (mem : h∈s100) (r : Nat) : iterR (8*r) h=h := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [show 8*(r+1)=8*r+8 by omega,iterR_add,ih]
    exact of_decide_eq_true (List.all_eq_true.mp cycle _ mem)

/-- The prefix can be chosen once for both resets. -/
theorem rewind {k h y t d : Nat} (wide : 257≤k) (head : h∈reps)
    (row : PhaseStep.Row k h y) (live : Immortal y)
    (late : 5163≤t) (z : readBit y t=false) (phase : t%8=d%8)
    (lo : 90≤d) (hi : d≤98) (w : List Bool) (hw : Blocks w) (len : (past w).length=d) :
    ∃ x, trace x d=past w ∧ iter F d x=iter F t y ∧
      x >>> (k+t-d-99)=h ∧ Immortal x := by
  have band := History.g1200.2 y row.2.1 t (k+t-1199) late (by rw [row.2.2.1]; omega)
  obtain ⟨x,tr,meet,hx⟩ := History.prescribeLate (k:=k+t-d) (by omega) lo (by omega)
    (by rw [show k+t-d+d=k+t by omega]; exact band : iter F t y >>> (k+t-d+d-1199) ∈ History.s1200)
    _ len
  have mx : Immortal x := MassFrontier.extend hw tr (by rw [meet]; exact (atReset live z).2)
  have sub : reps.all (fun v => decide (v ∈ s100)) = true := by decide +kernel
  have mem := of_decide_eq_true (List.all_eq_true.mp sub _ head)
  have eq := congrArg (fun u : Nat => u >>> (k+t-99)) meet
  change iter F d x >>> (k+t-99) = iter F t y >>> (k+t-99) at eq
  rw [show k+t-99=k+t-d-99+d by omega,iter_F_shiftRight,
      show k+t-d-99+d=k-99+t by omega,iter_F_shiftRight,row.2.2.2.2,
      show t=8*((t-d)/8)+d by omega,iterR_add,turn mem,show 8*((t-d)/8)+d=t by omega] at eq
  have undo := congrArg (iterR (104-d)) eq
  rw [← iterR_add,← iterR_add,show d+(104-d)=8*13 by omega,turn hx,turn mem] at undo
  exact ⟨x,tr,meet,undo,mx⟩

def Framed (k h v x : Nat) := x≠0 ∧ x.log2=k ∧ x >>> (k-99)=h ∧
  x%2^80=v ∧ Immortal x

theorem framed_of_prefix {x k h v d : Nat} (wide : 99≤k) (head : h∈reps)
    (high : x >>> (k-99)=h) (live : Immortal x) (mem : v∈Odd80.codes)
    (lo : 90≤d) {w tail : List Bool} (lw : (past w).length=74)
    (init : trace v 80=past w++block6) (first : tail.take 6=block6)
    (tr : trace x d=past (w++tail)) : Framed k h v x := by
  have sub : reps.all (fun a => decide (a ∈ s100)) = true := by decide +kernel
  obtain ⟨nz,size⟩ := size_of_head wide (u:=x)
    (by rw [high]; exact of_decide_eq_true (List.all_eq_true.mp sub _ head))
  have app : past (w++tail)=past w++tail := by simp [past,List.append_assoc]
  have te := trace_take x 80 d (by omega)
  rw [tr,app,List.take_append,lw,List.take_of_length_le (by omega : (past w).length ≤ 80),
    show 80-74=6 by decide,first,← init] at te
  have low := (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mp te.symm
  rw [Nat.mod_eq_of_lt (Odd80.codeFacts.2.2 v mem).1] at low
  exact ⟨nz,size,high,low,live⟩
end Frame80
