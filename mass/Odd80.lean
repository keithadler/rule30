import History100
import Odd34
open Ruliology.CellularAutomata
open Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge Rule30LateTwins Adjacent MassFrontier
namespace Odd80
-- Adapt the private ForcedSwitch prefix argument to 100 steps.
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

private theorem extend {x d : Nat} {b : List Bool} (choice : Blocks b)
    (tr : trace x d = past b) (live : Immortal (iter F d x)) : Immortal x := by
  intro h
  apply survivesTo_mono (show h ≤ d+(h+1) by omega)
  unfold SurvivesTo
  rw [trace_add,tr]
  unfold past
  rw [List.append_assoc block10 block6]
  exact (glue _ (.ten (.six choice)) _ (live _) (by simp [trace])).1

private theorem prepend100 {y t : Nat} (nz : y ≠ 0) (late : 4804 ≤ t)
    (live : Immortal (iter F t y)) (b : List Bool) (choice : Blocks b)
    (d : Nat) (len : (past b).length = d) (bounds : 16 ≤ d ∧ d ≤ 98) :
    ∃ z, Candidate z (y.log2+t-d) ∧ iter F d z = iter F t y ∧ trace z d = past b := by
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
  refine ⟨iter F m u,⟨?_,?_,?_,code,extend choice hist (eq.symm ▸ live)⟩,eq,hist⟩
  · rw [show y.log2+t-d = u.log2+m by omega]
    exact Top_iter (top_log2 nzU) m
  · have h := second nzU (m-1)
    rw [show m-1+1=m by omega,show u.log2+(m-1)=y.log2+t-d-1 by omega] at h
    exact h
  · have h := third nzU (m-2)
    rw [show m-2+2=m by omega,show u.log2+(m-2)=y.log2+t-d-2 by omega] at h
    exact h

def codes : List Nat := [593562502978903736287574, 723372241025597851009366, 472786193151180419334486, 359612108113246202855766, 72674900132505994625366, 144868637796953829114198, 1074907982007653445370198, 1177537967787976052146518, 8291368269573485723990, 21556415272576387875158, 383106167977015714480470, 1056541453875930315325782]
theorem codeFacts : codes.length = 12 ∧ codes.Nodup ∧
    ∀ v ∈ codes, v < 2^80 ∧ v % 2^34 = Odd34.residue := by
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false]
  refine ⟨rfl,by decide +kernel,?_⟩
  intro v hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem init {v : Nat} (mem : v ∈ codes) :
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

theorem tail {d : Nat} (lo : 90 ≤ d) (hi : d ≤ 98) (even : d%2=0) :
    ∃ b, Blocks b ∧ 74+b.length=d ∧ b.take 6 = block6 := by
  have e : d=90 ∨ d=92 ∨ d=94 ∨ d=96 ∨ d=98 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,.six (.ten (.empty)),rfl,rfl⟩
  · exact ⟨_,.six (.six (.six (.empty))),rfl,rfl⟩
  · exact ⟨_,.ten (.ten (.empty)),rfl,rfl⟩
  · exact ⟨_,.six (.six (.ten (.empty))),rfl,rfl⟩
  · exact ⟨_,.six (.six (.six (.six (.empty)))),rfl,rfl⟩
theorem combine {w b : List Bool} (a : Blocks w) (c : Blocks b) : Blocks (w++b) := by
  induction a with
  | empty => exact c
  | six _ ih => rw [List.append_assoc]; exact .six ih
  | ten _ ih => rw [List.append_assoc]; exact .ten ih

def Family (k : Nat) := ∃ d Z, 90 ≤ d ∧ d ≤ 98 ∧
  ∀ v ∈ codes, ∃ x, SwitchParent x k k ∧ x % 2^80 = v ∧
    Immortal (x+2^k) ∧ iter F d (x+2^k) = Z

theorem every {y : Nat} (s : Immortal y) (par : y.log2%2=1)
    (k : Nat) (big : y.log2+4714 ≤ k) (odd : k%2=1) : Family k := by
  let r := (k+90-y.log2)/2
  obtain ⟨i,hi,z,_⟩ := survivesTo_exists_reset_in_five_even_steps y r 1 (by decide) (s _)
  let t := 2*(r+i)
  let d := 90+2*i
  have e : y.log2+t=k+d := by unfold t r d; omega
  have range : 90 ≤ d ∧ d ≤ 98 ∧ d%2=0 := by unfold d; omega
  have live : Immortal (iter F t y) :=
    fun H => (survivesTo_shift_at_even_zero y (r+i) H (s _) z).1
  obtain ⟨b,hb,lb,first⟩ := tail range.1 range.2.1 range.2.2
  refine ⟨d,iter F t y,range.1,range.2.1,?_⟩
  intro v mem
  obtain ⟨w,hw,lw,tr⟩ := init mem
  have app : past (w++b) = past w ++ b := by simp [past,List.append_assoc]
  obtain ⟨u,c,eq,hist⟩ := prepend100 (nonzero s) (by omega) live _ (combine hw hb) d
    (by rw [app,List.length_append,lw,lb]) (by omega)
  rw [show y.log2+t-d=k by omega] at c
  have bit := odd_read (h := k-6) (by omega) (c.2.2.2.2 _)
  obtain ⟨x,p,perm,rfl⟩ := parent_of_bit (by omega) c bit
  refine ⟨x,p,?_,perm,eq⟩
  have te := trace_take (x+2^k) 80 d (by omega)
  rw [hist,app,List.take_append,lw,List.take_of_length_le (by omega : (past w).length ≤ 80),
    show 80-74=6 by decide,first,← tr] at te
  have low := (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mp te.symm
  rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : 80 ≤ k)),
    (add_two_pow_mod_and_bits p.2.1).2.1,Nat.mod_eq_of_lt (codeFacts.2.2 v mem).1] at low
  exact low

theorem narrow_of_code {v x : Nat} (mem : v ∈ codes)
    (low : x % 2^80 = v) : x % 2^34 = Odd34.residue := by
  have h := (codeFacts.2.2 v mem).2
  rw [← low,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 34 ≤ 80))] at h
  exact h

theorem all_odd {y : Nat} (s : Immortal y) (par : y.log2%2=1)
    (k : Nat) (big : y.log2+4714 ≤ k) (odd : k%2=1) : Odd34.Narrow k := by
  obtain ⟨_,_,_,_,all⟩ := every s par k big odd
  have mem : 593562502978903736287574 ∈ codes := by decide +kernel
  obtain ⟨x,p,lo,h,_⟩ := all _ mem
  exact ⟨x,p,narrow_of_code mem lo,h⟩

def Hole (k v H : Nat) := ∀ x, SwitchParent x k k → x % 2^80 = v →
  ¬ SurvivesTo (x+2^k) H
def Recurs := ∀ N, ∃ k v H, N ≤ k ∧ k%2=1 ∧ v ∈ codes ∧ Hole k v H

theorem reduce : Recurs ↔
    ∀ N, ∃ k H, N ≤ k ∧ k%2=1 ∧ Odd34.Dry k H ∧ Odd34.Dry (k+2) H := by
  constructor
  · intro gaps
    apply Odd34.criterion.mp
    intro y par s
    obtain ⟨k,v,H,big,odd,mem,ban⟩ := gaps (y.log2+4714)
    obtain ⟨_,_,_,_,all⟩ := every s par k big odd
    obtain ⟨x,p,low,live,_⟩ := all v mem
    exact ban x p low (live H)
  · intro gaps N
    obtain ⟨k,H,big,odd,ban,_⟩ := gaps N
    have mem : 593562502978903736287574 ∈ codes := by decide +kernel
    exact ⟨k,_,H,big,odd,mem,fun x p low => ban x p (narrow_of_code mem low)⟩
#print axioms codeFacts
#print axioms every
#print axioms all_odd
#print axioms reduce
end Odd80
