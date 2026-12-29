import DiagonalExcess
open Ruliology.CellularAutomata Rule30ZeroBoundary Rule30ZeroBoundary.IntegerForm
open Rule30ZeroCoastBridge Rule30SpacingRenormalization MassFrontier
namespace DiagonalLedger
set_option maxHeartbeats 1500000

/-- The PrizeKit eight-column translation forces an exact incoming count
at the cut before bit 9. No choice of a gap schedule is needed. -/
theorem flux {Y m H : Nat} (live : SurvivesTo Y H) (l : 9≤m) (hi : m+1<H) :
    b (D Y (m+1) 9)+b (carry Y (m+1) 9)=1 := by
  obtain ⟨G,hG,h⟩ := (survivesTo_iff_prefB35 Y H).mp live
  have tr (j t : Nat) (e : t+(j+9)≤H) :
      (iter F t Y).testBit (j+8)=recon (boundary (transform G)) (j+1) t := by
    rw [←reconstruction_translate G (inB35_implies_spaced G hG)]
    have r := history_eq_recon (rowOfNat Y) (j+9) t
    rw [zrow_rowOfNat] at r
    refine r.trans (recon_local _ _ ?_)
    intro i u
    rw [zrow_rowOfNat_col1]
    exact h _ (by omega)
  let t := m-8
  have c := tr 1 t (by unfold t;omega)
  have d := tr 0 (t+1) (by unfold t;omega)
  have e := tr 0 t (by unfold t;omega)
  change (iter F t Y).testBit 9=(recon (boundary (transform G)) (0+2) t) at c
  rw [recon_two] at c
  change (iter F t Y).testBit 9=xor (boundary (transform G) (t+1)) (boundary (transform G) t || false) at c
  change (iter F (t+1) Y).testBit 8=boundary (transform G) (t+1) at d
  change (iter F t Y).testBit 8=boundary (transform G) t at e
  unfold carry D
  simp only [Nat.add_sub_cancel,show m+1-9=t by unfold t;omega,show m+1-8=t+1 by unfold t;omega,
    show 9-1=8 by decide, show m-8=t by rfl,ite_eq_left (by omega : 9≤m+1),
    ite_eq_left (by omega : 8≤m),ite_eq_left (by omega : 8≤m+1),ite_eq_right (by decide : (9:Nat)≠0),c,d,e]
  have z : boundary (transform G) t=true ∨ boundary (transform G) (t+1)=true := by
    rcases Nat.mod_two_eq_zero_or_one t with par|par
    · right;rw [show t+1=2*(t/2)+1 by omega,boundary_odd]
    left;rw [show t=2*(t/2)+1 by omega,boundary_odd]
  rcases z with z|z
  · rw [z];cases boundary (transform G) (t+1) <;> rfl
  rw [z];cases boundary (transform G) t <;> rfl

theorem inside {Y a n H : Nat} (live : SurvivesTo Y H) (nz : Y≠0) (lo : Y.log2+1<a)
    (l : 9≤a) (hi : a+n<H) :
    2*mass Y (a+n) 9 + newCells Y a n 9 + n + b (carry Y a 9) =
    2*mass Y a 9 + ones Y a n + 2*bonds Y a n 9 + b (carry Y (a+n) 9) := by
  unfold newCells ones bonds acc
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    have e := (totals (m:=a+n) nz (by omega) 9).1
    have f := flux (m:=a+n) live (by omega) (by omega)
    have p := ih (by omega)
    have u : D Y (a+n+1) 0=readBit Y (a+n+1) := by simp [D,readBit]
    rw [u] at e
    simp only [sum,← Nat.add_assoc] at p ⊢
    omega
#print axioms flux
#print axioms inside
end DiagonalLedger
