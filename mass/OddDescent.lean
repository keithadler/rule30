import Odd80
open Ruliology.CellularAutomata
open Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge Rule30LateTwins Adjacent MassFrontier Odd80
namespace OddDescent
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

private theorem prepend {y t : Nat} (nz : y ≠ 0) (late : 4804 ≤ t)
    (b : List Bool) (d : Nat) (len : (past b).length = d) (bounds : 16 ≤ d ∧ d ≤ 98) :
    let k := y.log2+t-d
    ∃ z, (Top z k ∧ z.testBit (k-1) = true ∧ z.testBit (k-2) = false ∧
      z % 65536 = 33110) ∧ iter F d z = iter F t y ∧ trace z d = past b := by
  dsimp only
  let m := 100-d
  have pad : 2 ≤ m ∧ m+d = 100 := by unfold m; omega
  obtain ⟨u,tr,eq⟩ := History.histories100 nz late (List.replicate m false ++ past b)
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
  have size := Top_unique (Top_iter (top_log2 nzU) 100) top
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
private theorem init {v : Nat} (mem : v ∈ codes) :
    ∃ w, Blocks w ∧ (past w).length = 74 ∧
      trace v 80 = past w ++ block6 := by
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,.six (.six (.six (.six (.six (.six (.six (.six (.ten (.empty))))))))),rfl,by decide +kernel⟩
  · exact ⟨_,.six (.six (.six (.six (.six (.six (.six (.ten (.six (.empty))))))))),rfl,by decide +kernel⟩
  · exact ⟨_,.six (.six (.six (.six (.six (.six (.ten (.six (.six (.empty))))))))),rfl,by decide +kernel⟩
  · exact ⟨_,.six (.six (.six (.six (.six (.ten (.six (.six (.six (.empty))))))))),rfl,by decide +kernel⟩
  · exact ⟨_,.six (.six (.six (.six (.ten (.six (.six (.six (.six (.empty))))))))),rfl,by decide +kernel⟩
  · exact ⟨_,.six (.six (.six (.ten (.six (.six (.six (.six (.six (.empty))))))))),rfl,by decide +kernel⟩
  · exact ⟨_,.six (.six (.six (.ten (.ten (.ten (.ten (.empty))))))),rfl,by decide +kernel⟩
  · exact ⟨_,.six (.six (.ten (.six (.six (.six (.six (.six (.six (.empty))))))))),rfl,by decide +kernel⟩
  · exact ⟨_,.six (.six (.ten (.six (.ten (.ten (.ten (.empty))))))),rfl,by decide +kernel⟩
  · exact ⟨_,.six (.six (.ten (.ten (.six (.ten (.ten (.empty))))))),rfl,by decide +kernel⟩
  · exact ⟨_,.six (.six (.ten (.ten (.ten (.six (.ten (.empty))))))),rfl,by decide +kernel⟩
  · exact ⟨_,.six (.six (.ten (.ten (.ten (.ten (.six (.empty))))))),rfl,by decide +kernel⟩

private theorem tail {d : Nat} (lo : 90 ≤ d) (hi : d ≤ 98) (even : d%2=0) :
    ∃ b, Blocks b ∧ 74+b.length=d ∧ b.take 6 = block6 := by
  have e : d=90 ∨ d=92 ∨ d=94 ∨ d=96 ∨ d=98 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,.six (.ten (.empty)),rfl,rfl⟩
  · exact ⟨_,.six (.six (.six (.empty))),rfl,rfl⟩
  · exact ⟨_,.ten (.ten (.empty)),rfl,rfl⟩
  · exact ⟨_,.six (.six (.ten (.empty))),rfl,rfl⟩
  · exact ⟨_,.six (.six (.six (.six (.empty)))),rfl,rfl⟩
private theorem combine {w b : List Bool} (a : Blocks w) (c : Blocks b) : Blocks (w++b) := by
  induction a with
  | empty => exact c
  | six _ ih => rw [List.append_assoc]; exact .six ih
  | ten _ ih => rw [List.append_assoc]; exact .ten ih


def limit (k H : Nat) := max (k+2) H

theorem descend {y k H v : Nat} (odd : y.log2%2=1) (par : k%2=1)
    (big : y.log2+4714 ≤ k) (mem : v ∈ codes) (ban : Hole k v H) :
    ¬ SurvivesTo y (k-y.log2 + limit k H) := by
  intro s
  have nz : y ≠ 0 := by intro eq; subst y; contradiction
  have fit : k+2 ≤ limit k H ∧ H ≤ limit k H := by unfold limit; omega
  let r := (k+90-y.log2)/2
  obtain ⟨i,hi,z,_⟩ := survivesTo_exists_reset_in_five_even_steps y r 1 (by decide) (survivesTo_mono (by unfold r; omega) s)
  let t := 2*(r+i)
  let d := 90+2*i
  have e : y.log2+t=k+d := by unfold t r d; omega
  have range : 90 ≤ d ∧ d ≤ 98 ∧ d%2=0 := by unfold d; omega

  let h := limit k H-d
  have pos : h ≠ 0 := by unfold h; omega
  have ok : SurvivesTo (iter F t y) h := (survivesTo_shift_at_even_zero y (r+i) h
    (survivesTo_mono (by change t+h ≤ _; unfold h; omega) s) z).1
  obtain ⟨b,hb,lb,first⟩ := tail range.1 range.2.1 range.2.2
  obtain ⟨w,hw,lw,tr⟩ := init mem
  have app : past (w++b) = past w ++ b := by simp [past,List.append_assoc]
  obtain ⟨u,⟨top,one,two,code⟩,eq,hist⟩ := prepend nz (t := t) (by omega) (w++b) d
    (by rw [app,List.length_append,lw,lb]) (by omega)
  rw [show y.log2+t-d=k by omega] at top one two
  have full : SurvivesTo u (limit k H) := by
    unfold SurvivesTo
    rw [show limit k H=d+h by unfold h; omega,trace_add,hist,eq]
    unfold past
    rw [List.append_assoc block10 block6]
    exact (glue _ (.ten (.six (combine hw hb))) _ ok
      (fun e => pos ((trace_length _ _).symm.trans (congrArg List.length e)))).1
  have mark := odd_read (y := u) (h := k-6) (by omega) (survivesTo_mono (by omega) full)
  have te := trace_take u 80 d (by omega)
  rw [hist,app,List.take_append,lw,List.take_of_length_le (by omega : (past w).length ≤ 80),
    show 80-74=6 by decide,first,← tr] at te
  have lo := (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mp te.symm
  rw [Nat.mod_eq_of_lt (codeFacts.2.2 v mem).1] at lo
  have znz : u ≠ 0 := by omega
  have l := Top_unique (top_log2 znz) top
  have hiZ : u < 2^(k+1) := (Nat.log2_lt znz).mp (by omega)
  let x := u % 2^k
  have wl : x < 2^k := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have e : u = x+2^k := split_top hiZ top.1
  have low : x % 65536 = 33110 := by
    change u % 2^k % 2^16 = 33110
    rw [Nat.mod_mod_of_dvd u (Nat.pow_dvd_pow 2 (by omega : 16 ≤ k))]
    exact code
  have prev : SurvivesTo x k := (survivesTo_mod_pow2 u k).mpr (survivesTo_mono (by omega) full)
  have dead : ¬ SurvivesTo x (k+1) := by
    have alive : SurvivesTo (x+2^k) (k+1) := by rw [← e]; exact survivesTo_mono (by omega) full
    rw [drop_bit (by omega) wl alive,← e,mark]
    decide

  have plus : SurvivesTo (x+2^k) (limit k H) := by rw [← e]; exact full
  have test := (eligible_iff (by omega) wl (Nat.le_refl _) prev dead).mpr
    ⟨survivesTo_mono (by omega) plus,Or.inr (survivesTo_mono (by omega) plus)⟩
  have tag : x % 2^80 = v := by
    unfold x
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : 80 ≤ k)),lo]
  exact ban x ⟨by omega,wl,by simp [x,Nat.testBit_mod_two_pow,show k-1 < k by omega,one],
    by simp [x,Nat.testBit_mod_two_pow,show k-2 < k by omega,two],low,by omega,prev,dead,test⟩
    tag (survivesTo_mono (by omega) plus)

theorem dry {k H v : Nat} (par : k%2=1) (mem : v ∈ codes) (ban : Hole k v H)
    (j : Nat) (odd : j%2=1) (small : j+4714 ≤ k) :
    Odd34.Dry j (k-j+limit k H) := by
  intro x p _
  have nz : x+2^j ≠ 0 := by have := Nat.pow_pos (n := j) (by decide : 0 < 2); omega
  have size := (Nat.log2_eq_iff nz).mpr
    (And.intro (by omega : 2^j ≤ x+2^j) (add_two_pow_mod_and_bits p.2.1).1)
  have d := descend (y := x+2^j) (by omega) par (by omega) mem ban
  rwa [size] at d
#print axioms descend
#print axioms dry
end OddDescent
