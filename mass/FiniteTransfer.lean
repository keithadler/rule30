import Predictions
open Ruliology.CellularAutomata
open Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge Rule30LateTwins Adjacent MassFrontier
namespace FiniteTransfer
-- Finite variants of the private ForcedSwitch construction.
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

private theorem fill (d : Nat) (even : d%2 = 0) (lo : 32 ≤ d) (hi : d ≤ 42) :
    ∃ b, Blocks b ∧ (past b).length = d := by
  have h : d=32 ∨ d=34 ∨ d=36 ∨ d=38 ∨ d=40 ∨ d=42 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,.six (.ten .empty),rfl⟩
  · exact ⟨_,.six (.six (.six .empty)),rfl⟩
  · exact ⟨_,.ten (.ten .empty),rfl⟩
  · exact ⟨_,.six (.six (.ten .empty)),rfl⟩
  · exact ⟨_,.six (.six (.six (.six .empty))),rfl⟩
  · exact ⟨_,.ten (.ten (.six .empty)),rfl⟩


private theorem prepend {y t : Nat} (nz : y ≠ 0) (late : 1921 ≤ t)
    (b : List Bool) (d : Nat) (len : (past b).length = d) (bounds : 16 ≤ d ∧ d ≤ 42) :
    let k := y.log2+t-d
    ∃ z, (Top z k ∧ z.testBit (k-1) = true ∧ z.testBit (k-2) = false ∧
      z % 65536 = 33110) ∧ iter F d z = iter F t y ∧ trace z d = past b := by
  dsimp only
  let m := 44-d
  have pad : 2 ≤ m ∧ m+d = 44 := by unfold m; omega
  obtain ⟨u,tr,eq⟩ := History.histories44 nz late (List.replicate m false ++ past b)
    (by rw [List.length_append,List.length_replicate,len]; exact pad.2)
  rw [← pad.2,trace_add] at tr
  have hist : trace (iter F m u) d = past b :=
    List.append_inj_right tr (by rw [trace_length,List.length_replicate])
  have code : iter F m u % 65536 = 33110 := by
    have p := trace_take (iter F m u) 16 d bounds.1
    rw [hist] at p
    have same : trace (iter F m u) 16 = trace 33110 16 := by
      rw [← p]
      rfl
    exact (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mp same
  have nzU : u ≠ 0 := by
    intro zero
    have z (n : Nat) : iter F n 0 = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [iter,ih]; rfl
    rw [zero,z] at code
    contradiction
  have top := Top_iter (top_log2 nz) t
  rw [← eq] at top
  have size := Top_unique (Top_iter (top_log2 nzU) 44) top
  rw [← pad.2,iter_F_add] at eq
  refine ⟨iter F m u,⟨?_,?_,?_,code⟩,eq,hist⟩
  · rw [show y.log2+t-d = u.log2+m by omega]
    exact Top_iter (top_log2 nzU) m
  · have h := second nzU (m-1)
    rw [show m-1+1=m by omega,show u.log2+(m-1)=y.log2+t-d-1 by omega] at h
    exact h
  · have h := third nzU (m-2)
    rw [show m-2+2=m by omega,show u.log2+(m-2)=y.log2+t-d-2 by omega] at h
    exact h

set_option maxHeartbeats 1500000 in
theorem transfer_seed {n H u j k y : Nat} (long : n ≤ H)
    (nz : y ≠ 0) (size : y.log2 = j)
    (surv : SurvivesTo y (n+42-j+H)) (atU : iter F (n+42-j) y = u)
    (far : j+1887 ≤ k) (lt : k<n) (par : k%2=j%2)
    (tick : readBit y (2*k-j-6) = true) : Arrives n H u k := by
  let r := (k+34-j)/2
  obtain ⟨i,hi,zero,_⟩ := survivesTo_exists_reset_in_five_even_steps y r 1 (by decide)
    (survivesTo_mono (by unfold r; omega) surv)
  let t := 2*(r+i)
  let d := 34+2*i
  have eq : j+t = k+d := by unfold t d r; omega
  have bounds : 34 ≤ d ∧ d ≤ 42 ∧ d%2 = 0 := by unfold d; omega
  obtain ⟨b,blocks,len⟩ := fill d bounds.2.2 (by omega) bounds.2.1
  obtain ⟨z,⟨top,one,two,code⟩,meet,tr⟩ := prepend nz (t := t) (by omega) b d len (by omega)
  rw [show y.log2+t-d = k by omega] at top one two
  let h := n+42-k+H-d
  have pos : h ≠ 0 := by unfold h; omega
  have ok : SurvivesTo (iter F t y) h := (survivesTo_shift_at_even_zero y (r+i) h
    (survivesTo_mono (by change t+h ≤ _; unfold h; omega) surv) zero).1
  have full : SurvivesTo z (n+42-k+H) := by
    unfold SurvivesTo
    rw [show n+42-k+H=d+h by unfold h; omega,trace_add,tr,meet]
    unfold past
    rw [List.append_assoc block10 block6]
    exact (glue _ (.ten (.six blocks)) _ ok
      (fun e => pos ((trace_length _ _).symm.trans (congrArg List.length e)))).1
  have endpoint : iter F (n+42-k) z = u := by
    rw [show n+42-k=d+(n+42-k-d) by omega,iter_F_add,meet,← iter_F_add,
      show t+(n+42-k-d)=n+42-j by omega]
    exact atU
  have mark : readBit z (k-6) = true := by
    unfold readBit
    rw [show k-6=d+(k-6-d) by omega,iter_F_add,meet,← iter_F_add,
      show t+(k-6-d)=2*k-j-6 by omega]
    exact tick
  have znz : z ≠ 0 := by omega
  have l := Top_unique (top_log2 znz) top
  have hiZ : z < 2^(k+1) := (Nat.log2_lt znz).mp (by omega)
  let w := z % 2^k
  have wl : w < 2^k := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have e : z = w+2^k := split_top hiZ top.1
  have low : w % 65536 = 33110 := by
    change z % 2^k % 2^16 = 33110
    rw [Nat.mod_mod_of_dvd z (Nat.pow_dvd_pow 2 (by omega : 16 ≤ k))]
    exact code
  have prev : SurvivesTo w k := (survivesTo_mod_pow2 z k).mpr (survivesTo_mono (by omega) full)
  have dead : ¬ SurvivesTo w (k+1) := by
    have alive : SurvivesTo (w+2^k) (k+1) := by rw [← e]; exact survivesTo_mono (by omega) full
    rw [drop_bit (by omega) wl alive,← e,mark]
    decide
  exact ⟨w,wl,by omega,by simp [w,Nat.testBit_mod_two_pow,show k-1 < k by omega,one],
    by simp [w,Nat.testBit_mod_two_pow,show k-2 < k by omega,two],low,prev,dead,
    by rw [← e]; exact full,by rw [← e]; exact endpoint⟩

theorem transfer_from {n H u j k : Nat} (long : n ≤ H) (a : Arrives n H u j)
    (far : j+1887 ≤ k) (lt : k<n) (par : k%2=j%2)
    (mark : ∀ v, SurvivesTo v (n+42-j+H) → iter F (n+42-j) v = u →
      readBit v (2*k-j-6) = true) : Arrives n H u k := by
  obtain ⟨x,small,_,_,_,_,_,_,surv,atU⟩ := a
  let y := x+2^j
  have nz : y ≠ 0 := by unfold y; have := Nat.pow_pos (n := j) (by decide : 0 < 2); omega
  have size : y.log2 = j := (Nat.log2_eq_iff nz).mpr
    ⟨by unfold y; omega,(add_two_pow_mod_and_bits small).1⟩
  exact transfer_seed long nz size surv atU far lt par (mark y surv atU)

theorem transfer {n H u j k : Nat} (long : n ≤ H) (a : Arrives n H u j)
    (far : j+1887 ≤ k) (p : Predicted n u (j%2) k) : Arrives n H u k := by
  obtain ⟨late,lt,par,bit⟩ := p
  apply transfer_from long a far lt par
  intro v _ eq
  unfold readBit at bit
  rw [← eq,← iter_F_add,show n+42-j+(2*k-n-48)=2*k-j-6 by omega] at bit
  exact bit

theorem odd_fill {n H u j k : Nat} (long : n ≤ H) (a : Arrives n H u j)
    (far : j+1887 ≤ k) (lt : k<n) (odd : j%2=1) (ko : k%2=1) :
    Arrives n H u k := by
  apply transfer_from long a far lt (by omega)
  intro v s _
  exact odd_read (by omega) (survivesTo_mono (by omega) s)

#print axioms transfer
#print axioms odd_fill
end FiniteTransfer
