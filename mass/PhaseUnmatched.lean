import PhaseCone
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Frame80 HeadBand Rule30LateTwins MassFrontier PhaseStep
namespace PhaseCone

def blocks : Nat → List Bool
  | 0 => [false]
  | n+1 => false :: true :: true :: true :: true :: true :: blocks n

theorem blocks_ok (n : Nat) : n ≤ (blocks n).length ∧ accept (blocks n) = true := by
  induction n with
  | zero => decide
  | succ n ih =>
    constructor
    · simp only [blocks,List.length_cons]; omega
    · cases n <;> exact ih.2

set_option maxRecDepth 10000
theorem any_low (n : Nat) : ∃ z, z % 2^80=code ∧ SurvivesTo z n := by
  let w := trace code 74 ++ blocks (n+1)
  have len : n ≤ w.length ∧ 80 ≤ w.length := by
    have a := (blocks_ok n).1
    simp only [w,List.length_append,trace_length,blocks,List.length_cons]
    omega
  have legal : accept w = true := by
    have law : ∀ r : List Bool, accept r = true → accept (trace code 74 ++ block6 ++ r) = true := by
      intro r
      cases r with
      | nil => intro _; rfl
      | cons b r => cases b <;> intro a
                    · exact a
                    · contradiction
    unfold w
    rw [show blocks (n+1)=block6 ++ blocks n by rfl,← List.append_assoc]
    apply law
    exact (blocks_ok n).2
  obtain ⟨_,e⟩ := seedOfTrace_spec w
  have t := trace_take (seedOfTrace w) 80 w.length len.2
  rw [e] at t
  have low : w.take 80 = trace code 80 := by
    unfold w
    rw [List.take_append,trace_length,List.take_of_length_le (by rw [trace_length]; decide)]
    have f : (blocks (n+1)).take (80-74) = block6 := rfl
    rw [f]
    decide +kernel
  have b := (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mp (t.symm.trans low)
  exact ⟨_,b,survivesTo_mono len.1 (by unfold SurvivesTo; rw [e]; exact legal)⟩

theorem phase_ok : h ∈ s100 ∧ iterR 8 h = h := by decide +kernel

theorem unbounded (k : Nat) (big : 287 ≤ k) :
    ∃ y, NewCase k h y ∧ SurvivesTo y (k-180) := by
  let n := k-180
  obtain ⟨z,low,s⟩ := any_low n
  let y := z%2^n + 2^n*(h*2^81)
  have edge : y >>> n = h*2^81 := by
    unfold y
    rw [Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ (by exact Nat.pow_pos (by decide)),
      Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.pow_pos (by decide))),Nat.zero_add]
  have modEq : y%2^n = z%2^n := by simp [y,Nat.add_mod]
  have fit : SurvivesTo y n := (survivesTo_mod_pow2 _ _).mp
    (by rw [modEq]; exact (survivesTo_mod_pow2 _ _).mpr s)
  have top : 2^180 ≤ h*2^81 ∧ h*2^81 < 2^181 := by decide +kernel
  have lo : 2^k ≤ y := by
    rw [show k=n+180 by unfold n; omega,Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul_left _ top.1) (Nat.le_add_left _ _)
  have hi : y < 2^(k+1) := by
    rw [show k+1=n+181 by unfold n; omega,Nat.pow_add,Nat.mul_comm]
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2))).mp
    rw [← Nat.shiftRight_eq_div_pow,edge]; exact top.2
  have nz : y ≠ 0 := by have := Nat.pow_pos (n := k) (by decide : 0 < 2); omega
  have row : Row k h y := by
    refine ⟨hi,nz,(Nat.log2_eq_iff nz).mpr ⟨lo,hi⟩,?_,?_⟩
    · have dvd := Nat.pow_dvd_pow 2 (by unfold n; omega : 80 ≤ n)
      rw [← Nat.mod_mod_of_dvd y dvd,modEq,Nat.mod_mod_of_dvd _ dvd,low]
    · rw [show k-99=n+81 by unfold n; omega,Nat.shiftRight_add,edge]; decide +kernel
  have miss : found (k-8) h y = false := by
    rw [show k-8=(n-8)+180 by unfold n; omega]
    exact obstruction (by rw [Nat.sub_add_cancel (by unfold n; omega : 8≤n),edge])
  refine ⟨y,⟨row,miss,?_⟩,fit⟩
  intro large deep
  have m := forced_match (k := k-8) (h := h) (y := y) (by omega)
    (by rw [Nat.sub_add_cancel (by omega : 8≤k)]; exact row)
    (by rw [Nat.sub_add_cancel (by omega : 8≤k)]; exact deep)
    (survivesTo_mono (by unfold n; omega) fit)
  rw [miss] at m
  exact Bool.false_ne_true m

#print axioms unbounded
end PhaseCone

namespace PhaseCone
/-- Even among odd indices beyond any starting point, no uniform
finite observation horizon can reject all new cases. -/
theorem no_uniform (B H : Nat) :
    ∃ k y, B ≤ k ∧ k%2=1 ∧ NewCase k h y ∧ SurvivesTo y H := by
  let k := 2*(B+H)+287
  obtain ⟨y,a,s⟩ := unbounded k (by unfold k; omega)
  exact ⟨k,y,by unfold k; omega,by unfold k; omega,a,
    survivesTo_mono (by unfold k; omega) s⟩
#print axioms no_uniform
end PhaseCone
