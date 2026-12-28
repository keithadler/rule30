import FrameTests
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Frame80 HeadBand Rule30LateTwins MassFrontier Adjacent
namespace PhaseStep

def Row (k h z : Nat) := z < 2^(k+1) ∧ z ≠ 0 ∧ z.log2=k ∧
  z % 2^80=code ∧ z >>> (k-99) = h

def Excluded (k h H : Nat) := ∀ z, Row k h z → ¬ SurvivesTo z H

def phase := 1103278714878212197006488857447
set_option maxRecDepth 10000 in
theorem fail205 : Excluded 205 phase 112 := by
  have chk : (acceptRestWords true 0 31).all (fun w =>
      !(accept (trace (Cut124.unpack 106 0 (pack (pre ++ w)) + 2^106*phase) 112))) = true :=
    by decide +kernel
  rintro z ⟨_,_,_,low,top⟩ s
  have live := survivesTo_mono (show 106 ≤ 112 by decide) s
  have head : trace z 75 = pre := by
    have e : trace z 80 = trace code 80 :=
      (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mpr low
    rw [← trace_take z 75 80 (by decide),e]
    decide +kernel
  have eq : trace z 106 = pre ++ trace (iter F 75 z) 31 := by rw [← head,← trace_add]
  have rest : acceptRest true 0 (trace (iter F 75 z) 31) = true := by
    unfold SurvivesTo at live
    rw [eq] at live
    exact live
  have mem := (mem_acceptRestWords_iff _ true 0 (by decide) _).mpr ⟨trace_length _ _,rest⟩
  have bad := List.all_eq_true.mp chk _ mem
  change z >>> 106 = phase at top
  rw [← eq,Cut124.unpack_trace,← top,Nat.shiftRight_eq_div_pow,Nat.mod_add_div] at bad
  unfold SurvivesTo at s
  simp [s] at bad

def old := 89508603208601296591571202292099763649898881260323631588671830
def fresh := 22914202421401931927442227786775150108596440939766576492859851094

set_option maxRecDepth 10000 in
theorem counter : phase ∈ s100 ∧ iterR 8 phase = phase ∧
    Row 205 phase old ∧ SurvivesTo old 111 ∧
    Row 213 phase fresh ∧ SurvivesTo fresh 130 ∧ ¬ SurvivesTo fresh 131 := by
  unfold Row
  decide +kernel

theorem no_shift : ¬ (∀ k h H, h ∈ s100 → iterR 8 h = h →
    Excluded k h H → Excluded (k+8) h (H+8)) := by
  intro a
  obtain ⟨m,c,_,_,row,s,_⟩ := counter
  exact a 205 phase 112 m c fail205 fresh row (survivesTo_mono (by decide) s)

private theorem append_reset (w v : List Bool) (len : w.length%2=0)
    (ok : accept (w ++ [false]) = true) (tail : accept (false :: v) = true) :
    accept (w ++ false :: v) = true := by
  cases w with
  | nil => exact tail
  | cons b w =>
    simp only [List.length_cons] at len
    simp only [List.cons_append,accept,Bool.and_eq_true] at ok ⊢
    refine ⟨ok.1,?_⟩
    have a := ok.2
    rw [← acceptFinal_isSome_eq_acceptRest,acceptFinal_append] at a ⊢
    cases e : acceptFinal true 0 w with
    | none => rw [e] at a; contradiction
    | some q =>
      obtain ⟨o,r⟩ := q
      have p := acceptFinal_parity _ _ _ _ _ e
      rw [ite_eq_right (by omega : ¬ w.length%2=0)] at p
      subst o
      rw [e] at a
      change (acceptFinal false r [false]).isSome = true at a
      change (acceptFinal false r (false::v)).isSome = true
      have law : ∀ j, (acceptFinal false j [false]).isSome = true →
          (acceptFinal false j (false::v)).isSome = true := by
        intro j
        have t : acceptRest true 0 v = true := tail
        rw [acceptFinal_isSome_eq_acceptRest,acceptFinal_isSome_eq_acceptRest]
        match j with
        | 0 | 1 | 2 | 3 | 4 | _+5 => simp [acceptRest,gateNext,t]
      exact law r a

theorem inherit {x y H : Nat} (ok : SurvivesTo x 115)
    (eq : iter F 106 x = iter F 98 y) (s : SurvivesTo y (98+H)) :
    SurvivesTo x (106+H) := by
  by_cases short : H ≤ 9
  · exact survivesTo_mono (by omega) ok
  obtain ⟨i,hi,z,_⟩ := survivesTo_exists_reset_in_five_even_steps y 49 1
    (by decide) (survivesTo_mono (by omega) s)
  let t := 106+2*i
  have meet : iter F t x = iter F (2*(49+i)) y := by
    unfold t
    rw [iter_F_add,eq,← iter_F_add,show 98+2*i=2*(49+i) by omega]
  let d := H-2*i-1
  have live := (survivesTo_shift_at_even_zero y (49+i) (d+1)
    (survivesTo_mono (by unfold d; omega) s) z).1
  have pre := survivesTo_mono (show t+1 ≤ 115 by unfold t; omega) ok
  unfold SurvivesTo at pre live ⊢
  rw [trace_add,meet,trace,z] at pre
  rw [trace,z] at live
  rw [show 106+H=t+(d+1) by unfold t d; omega,trace_add,meet,trace,z]
  exact append_reset _ _ (by rw [trace_length]; unfold t; omega) pre live
#print axioms fail205
#print axioms counter
#print axioms no_shift
#print axioms inherit
end PhaseStep
