import FrameTests
import OddDescent
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins Adjacent MassFrontier HeadBand FiniteTransfer

namespace Frame80

/-- All seeds with a given head and suffix are tested, including those
whose leading cell is optional. -/
def ClearAt (k h v D : Nat) := ∀ u : Nat, u ≠ 0 → u.log2=k →
    u >>> (k-99)=h → u%2^80=v → ¬SurvivesTo u D

theorem synchronized {y k D v : Nat} (nz : y ≠ 0) (big : y.log2+5173 ≤ k)
    (par : k%2=y.log2%2) (mem : v ∈ Odd80.codes)
    (s : SurvivesTo y (k-y.log2+max 99 D)) :
    ∃ u : Nat, u ≠ 0 ∧ u.log2=k ∧ u >>> (k-99)=headAt y k ∧
      u%2^80=v ∧ SurvivesTo u D ∧ iter F 98 u = iter F (k-y.log2+98) y := by
  let r := (k+90-y.log2)/2
  obtain ⟨i,hi,z,_⟩ := survivesTo_exists_reset_in_five_even_steps y r 1
    (by decide) (survivesTo_mono (by unfold r; omega) s)
  let t := 2*(r+i)
  let d := 90+2*i
  have e : y.log2+t=k+d := by unfold t r d; omega
  have b : 90≤d ∧ d≤98 ∧ d%2=0 := by unfold d; omega
  let L := max 99 D-d
  have pos : L≠0 := by unfold L; omega
  have ok : SurvivesTo (iter F t y) L := (survivesTo_shift_at_even_zero y (r+i) L
    (survivesTo_mono (by change t+L ≤ _; unfold L; omega) s) z).1
  obtain ⟨tail,ht,lt,first⟩ := Odd80.tail b.1 b.2.1 b.2.2
  obtain ⟨w,hw,lw,init⟩ := Odd80.init mem
  have app : past (w++tail) = past w ++ tail := by simp [past,List.append_assoc]
  have len : (past (w++tail)).length=d := by rw [app,List.length_append,lw,lt]
  obtain ⟨u,tr,meet,head⟩ := History.prescribe nz (by omega) e (by omega) _ len
  have te := trace_take u 80 d (by omega)
  rw [tr,app,List.take_append,lw,List.take_of_length_le (by omega : (past w).length ≤ 80),
    show 80-74=6 by decide,first,← init] at te
  have low := (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mp te.symm
  rw [Nat.mod_eq_of_lt (Odd80.codeFacts.2.2 v mem).1] at low
  have unz : u ≠ 0 := by
    have p := (Odd80.codeFacts.2.2 v mem).2
    intro eq
    rw [eq,Nat.zero_mod] at low
    rw [← low,Nat.zero_mod] at p
    contradiction
  have top := Top_iter (top_log2 nz) t
  rw [← meet] at top
  have size := Top_unique (Top_iter (top_log2 unz) d) top
  refine ⟨u,unz,by omega,head,low,survivesTo_mono (show D ≤ d+L by unfold L; omega) ?_,?_⟩
  case refine_2 =>
    rw [show 98=d+(98-d) by omega,iter_F_add,meet,← iter_F_add]
    rw [show t+(98-d)=k-y.log2+(d+(98-d)) by omega]
  unfold SurvivesTo
  rw [trace_add,tr,meet]
  unfold past
  rw [List.append_assoc block10 block6]
  exact (OddDescent.glue _ (.ten (.six (Odd80.combine hw ht))) _ ok
    (fun a => pos ((trace_length _ _).symm.trans (congrArg List.length a)))).1

theorem transport {y k D v : Nat} (nz : y ≠ 0) (big : y.log2+5173 ≤ k)
    (par : k%2=y.log2%2) (mem : v ∈ Odd80.codes)
    (s : SurvivesTo y (k-y.log2+max 99 D)) :
    ∃ u : Nat, u ≠ 0 ∧ u.log2=k ∧ u >>> (k-99)=headAt y k ∧
      u%2^80=v ∧ SurvivesTo u D := by
  obtain ⟨u,nzU,size,head,low,surv,_⟩ := synchronized nz big par mem s
  exact ⟨u,nzU,size,head,low,surv⟩

/-- Two representatives of the two cycles under two steps. -/
def reps : List Nat := [992145261121046494135603373358,1101337690433202424432760815348]

theorem meetReps : s100.all (fun h => [0,2,4,6].any fun d =>
    decide (iterR d h ∈ reps)) = true := by decide +kernel

theorem align {y b : Nat} (nz : y ≠ 0) (big : y.log2+324≤b) :
    ∃ d, d≤6 ∧ d%2=0 ∧ headAt y (b+d) ∈ reps := by
  have mem : headAt y b ∈ s100 := g100.2 _ nz (b-y.log2) (b-99) (by omega) (by omega)
  obtain ⟨d,hd,e⟩ := List.any_eq_true.mp (List.all_eq_true.mp meetReps _ mem)
  simp at hd
  refine ⟨d,by omega,by omega,?_⟩
  rw [advance big]
  exact of_decide_eq_true e

theorem same {y k : Nat} (nz : y ≠ 0) (big : y.log2+324≤k) (r : Nat) :
    headAt y (k+8*r) = headAt y k := by
  have mem : headAt y k ∈ s100 := g100.2 _ nz (k-y.log2) (k-99) (by omega) (by omega)
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show k+8*(r+1)=k+8*r+8 by omega,advance (by omega : y.log2+324≤k+8*r),ih]
    exact of_decide_eq_true (List.all_eq_true.mp cycle _ mem)

#print axioms transport
#print axioms align
end Frame80
