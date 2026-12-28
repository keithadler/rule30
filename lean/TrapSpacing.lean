import Trap

/-! Predictions from a single event. The right edge of the known prefix
moves left by one cell per step, so no exterior inputs are needed. -/

namespace TrapSpacing

def predict (s : Nat) : Nat → Nat
  | 0 => s
  | n + 1 =>
    let r := predict s n
    ((r <<< 1) ||| (decide (n % 2 = 1)).toNat) ^^^ (r ||| (r >>> 1))

theorem predict_correct (x : Int → Bool) (alt : ∀ t : Nat, evo x t 0 = decide (t % 2 = 1))
    (t s : Nat) (hc : evo x t 0 = false) (hw : Win 16 x t s) (n i : Nat)
    (hi : i + n < 16) : (predict s n).testBit i = evo x (t+n) ((i : Int)+1) := by
  induction n generalizing i with
  | zero => exact hw.2 i hi
  | succ n ih =>
    have center : evo x (t+n) 0 = decide (n % 2 = 1) := by
      rw [alt] at hc ⊢
      simp at hc
      congr 1
      exact propext (by omega)
    rw [predict, Nat.testBit_xor, Nat.testBit_or (predict s n), Nat.testBit_shiftRight,
      Nat.add_comm 1 i, ih i (by omega), ih (i+1) (by omega), ← Nat.add_assoc,
      evo_at x (t+n) ((i : Int)+1) (i : Int) ((i : Int)+1+1) (by omega) rfl]
    congr 1
    cases i with
    | zero => rw [Nat.testBit_or, toNat_testBit_zero]; simp [center]
    | succ j =>
      rw [Nat.testBit_or, toNat_testBit_succ, Bool.or_false, Nat.testBit_shiftLeft]
      simp
      rw [ih j (by omega)]

set_option maxRecDepth 100000 in
theorem check_states : ∀ s ∈ trapBucket 0,
    (predict s 6).testBit 0 = s.testBit 4 ∧ (predict s 12).testBit 0 = false := by
  decide +kernel

theorem spacing (x : Int → Bool) (alt : ∀ t : Nat, evo x t 0 = decide (t % 2 = 1))
    (t a : Nat) (h : InTrap x t a) (he : ev x t = true) :
    ev x (t+6) = evo x t 5 ∧ ev x (t+12) = false := by
  have ha := (trap_cells x t a h he).1
  subst a
  obtain ⟨_, hc, s, hs, hw⟩ := h
  have p := check_states s hs
  rw [predict_correct x alt t s hc hw 6 0 (by decide), predict_correct x alt t s hc hw 12 0 (by decide),
    hw.2 4 (by decide)] at p
  have even : t % 2 = 0 := by rw [alt] at hc; simp at hc; omega
  unfold ev
  rw [alt, alt, decide_eq_false (by omega : ¬ (t+6)%2 = 1),
    decide_eq_false (by omega : ¬ (t+12)%2 = 1)]
  exact p

#print axioms spacing

/-- A short gap forces the next gap to be long. -/
theorem short_then_long (x : Int → Bool) (alt : ∀ t : Nat, evo x t 0 = decide (t % 2 = 1))
    (t a : Nat) (h : InTrap x t a) (he : ev x t = true) (short : ev x (t+6) = true) :
    ev x (t+16) = true ∧ ∀ n : Nat, 6 < n → n < 16 → ev x (t+n) = false := by
  obtain ⟨b, hb⟩ := trap_forever x alt t a h 6
  obtain ⟨e7, e8, e9, e10, e11, next⟩ := trap_gap x alt (t+6) b hb short
  rcases next with e12 | ⟨e12, e13, e14, e15, e16⟩
  · have no := (spacing x alt t a h he).2
    change ev x (t+12) = true at e12
    rw [no] at e12
    contradiction
  · refine ⟨e16, ?_⟩
    intro n hn hn'
    have : n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact e7
    · exact e8
    · exact e9
    · exact e10
    · exact e11
    · exact e12
    · exact e13
    · exact e14
    · exact e15

#print axioms short_then_long
end TrapSpacing
