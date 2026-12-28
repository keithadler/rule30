import PhasePull
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Frame80 HeadBand Rule30LateTwins MassFrontier Adjacent History
namespace PhaseStep

private theorem glue (w : List Bool) (choice : Blocks w)
    (v : List Bool) (ok : accept v = true) (ne : v ≠ []) :
    accept (w ++ v) = true ∧ w ++ v ≠ [] := by
  induction choice with
  | empty => exact ⟨ok,ne⟩
  | @six w _ ih =>
    rw [List.append_assoc]
    generalize w ++ v = z at ih ⊢
    cases z with
    | nil => exact False.elim (ih.2 rfl)
    | cons a z =>
      cases a
      · exact ⟨ih.1,by simp [block6]⟩
      · simp [accept] at ih
  | @ten w _ ih =>
    rw [List.append_assoc]
    generalize w ++ v = z at ih ⊢
    cases z with
    | nil => exact False.elim (ih.2 rfl)
    | cons a z =>
      cases a
      · exact ⟨ih.1,by simp [block10]⟩
      · simp [accept] at ih

def Deep (k y : Nat) := y >>> (k-1199) ∈ s1200

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem descend {k r y h H : Nat} (big : 1210 ≤ k) (small : r ≤ 11)
    (row : Row (k+8*r) h y) (band : Deep (k+8*r) y)
    (s : SurvivesTo y H) (long : 99 ≤ H+8*r) :
    ∃ x, Row k h x ∧ SurvivesTo x (H+8*r) ∧ iter F 106 x = iter F (106-8*r) y := by
  let j := 45-4*r
  obtain ⟨i,hi,zero,_⟩ := survivesTo_exists_reset_in_five_even_steps y j 1 (by decide)
    (survivesTo_mono (by unfold j; omega) s)
  let d := 90+2*i
  have range : 90≤d ∧ d≤98 ∧ d%2=0 := by unfold d; omega
  have time : d-8*r=2*(j+i) := by unfold j d; omega
  have mem : code ∈ Odd80.codes := by decide +kernel
  obtain ⟨b,hb,lb,first⟩ := Odd80.tail range.1 range.2.1 range.2.2
  obtain ⟨w,hw,lw,tr⟩ := Odd80.init mem
  have app : past (w++b) = past w ++ b := by simp [past,List.append_assoc]
  have len : (past (w++b)).length=d := by rw [app,List.length_append,lw,lb]
  obtain ⟨x,hist,meet,head⟩ := back (r := r) big (by omega) ⟨range.1,range.2.1⟩ band _ len
  have te := trace_take x 80 d (by omega)
  rw [hist,app,List.take_append,lw,List.take_of_length_le (by omega : (past w).length ≤ 80),
    show 80-74=6 by decide,first,← tr] at te
  have lo := (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mp te.symm
  rw [Nat.mod_eq_of_lt (Odd80.codeFacts.2.2 code mem).1] at lo
  have nz : x ≠ 0 := by intro eq; rw [eq] at lo; contradiction
  have top := Top_iter (top_log2 nz) d
  rw [meet] at top
  have sz := Top_unique top (Top_iter (top_log2 row.2.1) (d-8*r))
  rw [row.2.2.1] at sz
  have size : x.log2=k := by omega
  refine ⟨x,⟨(Nat.log2_lt nz).mp (by omega),nz,size,lo,head.trans row.2.2.2.2⟩,?_,?_⟩
  · let a := H+8*r-d
    have ok : SurvivesTo (iter F (d-8*r) y) a := by
      rw [time]
      exact (survivesTo_shift_at_even_zero y (j+i) a
        (survivesTo_mono (by unfold a; omega) s) zero).1
    unfold SurvivesTo
    rw [show H+8*r=d+a by unfold a; omega,trace_add,hist,meet]
    unfold past
    rw [List.append_assoc block10 block6]
    exact (glue _ (.ten (.six (Odd80.combine hw hb))) _ ok
      (fun e => by have l := trace_length (iter F (d-8*r) y) a; rw [e,List.length_nil] at l; unfold a at l; omega)).1
  · rw [show 106=d+(106-d) by omega,iter_F_add,meet,← iter_F_add,
      show d-8*r+(106-d)=d+(106-d)-8*r by omega]

theorem propagate {k r h H : Nat} (big : 1210 ≤ k) (small : r ≤ 11)
    (long : 99 ≤ H+8*r) (ban : Excluded k h (H+8*r)) :
    ∀ y, Row (k+8*r) h y → Deep (k+8*r) y → ¬ SurvivesTo y H := by
  intro y row band s
  obtain ⟨x,a,b,_⟩ := descend big small row band s long
  exact ban x a b
#print axioms descend
#print axioms propagate
end PhaseStep
