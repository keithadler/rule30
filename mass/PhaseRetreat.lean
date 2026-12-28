import PhaseCover
import BandRewind
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins Adjacent MassFrontier HeadBand FiniteTransfer

namespace Frame80
/-- Rewind a surviving row to any target width k whose reset window
is still ahead. The old source need not begin before that width. -/
theorem retreat {y k j D v : Nat} (wide : 1209≤k)
    (le : j≤k+90) (par : j%2=k%2) (mem : v ∈ Odd80.codes)
    (band : iter F (k+90-j) y >>> (k+90-1199) ∈ History.s1200)
    (s : SurvivesTo y (k+max 99 D-j)) :
    ∃ u d : Nat, 90≤d ∧ d≤98 ∧ u >>> (k-99) ∈ s100 ∧
      u%2^80=v ∧ SurvivesTo u D ∧ iter F d u = iter F (k+d-j) y := by
  let r := (k+90-j)/2
  obtain ⟨i,hi,z,_⟩ := survivesTo_exists_reset_in_five_even_steps y r 1
    (by decide) (survivesTo_mono (by unfold r; omega) s)
  let t := 2*(r+i)
  let d := 90+2*i
  have e : j+t=k+d := by unfold t r d; omega
  have b : 90≤d ∧ d≤98 ∧ d%2=0 := by unfold d; omega
  have high : iter F t y >>> (k+d-1199) ∈ History.s1200 := by
    rw [show t=k+90-j+(d-90) by omega,iter_F_add,
      show k+d-1199=k+90-1199+(d-90) by omega,iter_F_shiftRight]
    exact History.stays band _
  let L := max 99 D-d
  have pos : L≠0 := by unfold L; omega
  have ok : SurvivesTo (iter F t y) L := (survivesTo_shift_at_even_zero y (r+i) L
    (survivesTo_mono (by change t+L ≤ _; unfold L; omega) s) z).1
  obtain ⟨tail,ht,lt,first⟩ := Odd80.tail b.1 b.2.1 b.2.2
  obtain ⟨w,hw,lw,init⟩ := Odd80.init mem
  have app : past (w++tail) = past w ++ tail := by simp [past,List.append_assoc]
  have len : (past (w++tail)).length=d := by rw [app,List.length_append,lw,lt]
  obtain ⟨u,tr,meet,head⟩ := History.prescribeLate wide b.1 (by omega) high _ len
  have te := trace_take u 80 d (by omega)
  rw [tr,app,List.take_append,lw,List.take_of_length_le (by omega : (past w).length ≤ 80),
    show 80-74=6 by decide,first,← init] at te
  have low := (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mp te.symm
  rw [Nat.mod_eq_of_lt (Odd80.codeFacts.2.2 v mem).1] at low
  refine ⟨u,d,b.1,b.2.1,head,low,survivesTo_mono (show D ≤ d+L by unfold L; omega) ?_,by rw [show k+d-j=t by omega]; exact meet⟩
  unfold SurvivesTo
  rw [trace_add,tr,meet]
  unfold past
  rw [List.append_assoc block10 block6]
  exact (OddDescent.glue _ (.ten (.six (Odd80.combine hw ht))) _ ok
    (fun a => pos ((trace_length _ _).symm.trans (congrArg List.length a)))).1

theorem size_of_head {u k : Nat} (wide : 99≤k) (mem : u >>> (k-99) ∈ s100) :
    u≠0 ∧ u.log2=k := by
  have check : s100.all (fun a => decide (2^99 ≤ a ∧ a < 2^100)) = true := by decide +kernel
  have bounds := of_decide_eq_true (List.all_eq_true.mp check _ mem)
  rw [Nat.shiftRight_eq_div_pow] at bounds
  have pos := Nat.pow_pos (n := k-99) (by decide : 0<2)
  have a := (Nat.le_div_iff_mul_le pos).mp bounds.1
  have b := (Nat.div_lt_iff_lt_mul pos).mp bounds.2
  rw [← Nat.pow_add,show 99+(k-99)=k by omega] at a
  rw [← Nat.pow_add,show 100+(k-99)=k+1 by omega] at b
  have nz : u≠0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) a)
  exact ⟨nz,(Nat.log2_eq_iff nz).mpr ⟨a,b⟩⟩

private theorem undo {a : Nat} (mem : a∈s100) (d : Nat) (le : d≤104) :
    iterR (104-d) (iterR d a) = a := by
  rw [← iterR_add,show d+(104-d)=104 by omega]
  have c : s100.all (fun h => decide (iterR 104 h = h)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp c _ mem)

/-- Repeating the short head alone does not suffice. With the deeper
band present at tick 82, width k+8 inherits the exclusion at k. -/
theorem shift8 {k h v D y : Nat} (wide : 1209≤k) (mem : v ∈ Odd80.codes)
    (phase : h∈s100) (ban : ClearAt k h v D)
    (head : y >>> (k+8-99)=h)
    (band : iter F 82 y >>> (k+90-1199) ∈ History.s1200) :
    ¬ SurvivesTo y (max 99 D-8) := by
  intro s
  obtain ⟨u,d,lo,hi,hm,low,surv,meet⟩ := retreat (j := k+8) (y := y) (D := D)
    wide (by omega) (by omega) mem (by rw [show k+90-(k+8)=82 by omega]; exact band)
    (by rw [show k+max 99 D-(k+8)=max 99 D-8 by omega]; exact s)
  have eq := congrArg (fun z : Nat => z >>> (k+d-99)) meet
  rw [show k+d-99=k-99+d by omega,iter_F_shiftRight,
      show k-99+d=k+8-99+(k+d-(k+8)) by omega,iter_F_shiftRight,head] at eq
  have cycleH : iterR 8 h = h := of_decide_eq_true (List.all_eq_true.mp cycle _ phase)
  have e : iterR d h = iterR (k+d-(k+8)) h := by
    conv => lhs; rw [show d=8+(k+d-(k+8)) by omega,iterR_add,cycleH]
  rw [← e] at eq
  have same := congrArg (iterR (104-d)) eq
  rw [undo hm _ (by omega),undo phase _ (by omega)] at same
  obtain ⟨nz,size⟩ := size_of_head (by omega : 99≤k) hm
  exact ban u nz size same low surv
#print axioms retreat
#print axioms shift8
end Frame80
