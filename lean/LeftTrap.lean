import TrapSpacing

/-! Reconstruct the left half at any trap event, using only the blocks
10 and 6+10 in physical time. Low bits are early times. -/
namespace LeftTrap

def words (n : Nat) : List Nat :=
  if n = 0 then [0] else
    (words (n-10)).map (fun c => (c <<< 10) ||| 1022) ++
    (words (n-16)).map (fun c => (c <<< 16) ||| 65470)
termination_by n

def hit (w : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | n+1, r, c => (decide (w = 0) && c.testBit 0) ||
    hit (w-1) n c ((c >>> 1) ^^^ (c ||| r))

def Matches (x : Int → Bool) (t n c : Nat) (i : Int) : Prop :=
  ∀ j : Nat, j < n → c.testBit j = evo x (t+j) i

theorem sound (x : Int → Bool) (t : Nat) (i : Int) (n w r c : Nat)
    (hc : Matches x t n c i)
    (ho : ∀ j : Nat, j < n → (c ||| r).testBit j = (evo x (t+j) i || evo x (t+j) (i+1)))
    (h : hit w n r c = true) :
    ∃ j : Nat, w ≤ j ∧ j < n ∧ evo x t (i - j) = true := by
  induction n generalizing i w r c with
  | zero => simp [hit] at h
  | succ n ih =>
    rw [hit, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨0, by omega, by omega, by simpa using (hc 0 (by omega)).symm.trans h.2⟩
    · have hl : Matches x t n ((c >>> 1) ^^^ (c ||| r)) (i-1) := by
        intro j hj
        rw [Nat.testBit_xor, Nat.testBit_shiftRight, Nat.add_comm 1 j,
          hc (j+1) (by omega), ho j (by omega), ← Nat.add_assoc]
        exact (rb_left _ _ _ _ (evo_succ x (t+j) i)).symm
      obtain ⟨j, hj, hn, he⟩ := ih (i-1) (w-1) c _ hl (by
        intro k hk
        rw [Nat.testBit_or, hl k hk, hc k (by omega), Int.sub_add_cancel]) h
      exact ⟨j+1, by omega, by omega, by rw [show i - (↑(j+1 : Nat)) = i-1-j by omega]; exact he⟩

variable (x : Int → Bool) (alt : ∀ t : Nat, evo x t 0 = decide (t % 2 = 1))
include alt

theorem neighbor (t : Nat) : evo x t (-1) = !ev x t := by
  have h := evo_at x t 0 (-1) 1 rfl rfl
  rw [alt_flip x alt t] at h
  unfold ev
  cases hc : evo x t 0 <;> rw [hc] at h
  · exact p2_a _ _ h
  · exact p2_b _ _ h

omit alt in
theorem join (t n k b c : Nat) (hb : b < 2^k)
    (lo : Matches x t k b (-1)) (hi : Matches x (t+k) (n-k) c (-1)) :
    Matches x t n ((c <<< k) ||| b) (-1) := by
  intro j hj
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h : j < k
  · simp [Nat.not_le.mpr h, lo j h]
  · have z : b.testBit j = false := Nat.testBit_lt_two_pow (by
      exact Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [z, Nat.le_of_not_lt h, hi (j-k) (by omega), show t+k+(j-k) = t+j by omega]

theorem realized (n t a : Nat) (ht : InTrap x t a) (he : ev x t = true) :
    ∃ c ∈ words n, Matches x t n c (-1) := by
  induction n using Nat.strongRecOn generalizing t a with
  | ind n ih =>
    rw [words]
    split
    · rename_i h
      exact ⟨0, by simp, fun j hj => by omega⟩
    rename_i hn
    obtain ⟨e1,e2,e3,e4,e5,hg⟩ := trap_gap x alt t a ht he
    rcases hg with e6 | ⟨e6,e7,e8,e9,e10⟩
    · obtain ⟨e16,mid⟩ := TrapSpacing.short_then_long x alt t a ht he e6
      obtain ⟨b,hb⟩ := trap_forever x alt t a ht 16
      obtain ⟨c,hc,hm⟩ := ih (n-16) (by omega) _ _ hb e16
      refine ⟨_, List.mem_append.mpr (.inr (List.mem_map.mpr ⟨c,hc,rfl⟩)), join x t n 16 65470 c (by decide) ?_ hm⟩
      intro j hj
      rw [neighbor x alt]
      by_cases hj' : 6 < j
      · rw [mid j hj' hj]
        exact (by decide : ∀ i : Nat, i < 16 → 6 < i → Nat.testBit 65470 i = true) j hj hj'
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp only [Nat.add_zero,he,e1,e2,e3,e4,e5,e6] <;> decide
    · obtain ⟨b,hb⟩ := trap_forever x alt t a ht 10
      obtain ⟨c,hc,hm⟩ := ih (n-10) (by omega) _ _ hb e10
      refine ⟨_, List.mem_append.mpr (.inl (List.mem_map.mpr ⟨c,hc,rfl⟩)), join x t n 10 1022 c (by decide) ?_ hm⟩
      intro j hj
      rw [neighbor x alt]
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp only [Nat.add_zero,he,e1,e2,e3,e4,e5,e6,e7,e8,e9] <;> decide

theorem depth (t a n w : Nat) (ht : InTrap x t a) (he : ev x t = true)
    (cert : (words n).all (hit w n 0) = true) :
    ∃ d : Nat, w < d ∧ d ≤ n ∧ evo x t (-(d : Int)) = true := by
  obtain ⟨c,hc,hm⟩ := realized x alt n t a ht he
  have ho : ∀ j : Nat, j < n → (c ||| 0).testBit j =
      (evo x (t+j) (-1) || evo x (t+j) (-1+1)) := by
    intro j hj
    rw [Nat.or_zero, hm j hj, neighbor x alt, show (-1+1 : Int) = 0 by decide]
    unfold ev
    cases evo x (t+j) 0 <;> simp
  obtain ⟨j,hj,hn,h⟩ := sound x t (-1) n w 0 c hm ho (List.all_eq_true.mp cert c hc)
  exact ⟨j+1, by omega, by omega, by rw [show -(↑(j+1 : Nat) : Int) = -1-j by omega]; exact h⟩

end LeftTrap

namespace LeftTrap
set_option maxRecDepth 1000000 in
theorem cert100 : (words 100).all (hit 93 100 0) = true := by decide +kernel

theorem depth100 (x : Int → Bool) (alt : ∀ t : Nat, evo x t 0 = decide (t % 2 = 1))
    (t a : Nat) (ht : InTrap x t a) (he : ev x t = true) :
    ∃ d : Nat, 93 < d ∧ d ≤ 100 ∧ evo x t (-(d : Int)) = true :=
  depth x alt t a 100 93 ht he cert100
#print axioms depth100
end LeftTrap

namespace LeftTrap
set_option maxRecDepth 1000000 in
theorem cert130 : (words 130).all (hit 119 130 0) = true := by decide +kernel

theorem depth130 (x : Int → Bool) (alt : ∀ t : Nat, evo x t 0 = decide (t % 2 = 1))
    (t a : Nat) (ht : InTrap x t a) (he : ev x t = true) :
    ∃ d : Nat, 119 < d ∧ d ≤ 130 ∧ evo x t (-(d : Int)) = true :=
  depth x alt t a 130 119 ht he cert130
#print axioms depth130
end LeftTrap
