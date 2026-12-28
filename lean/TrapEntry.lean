import LeftTrap

namespace LeftTrap
variable (x : Int → Bool) (alt : ∀ t : Nat, evo x t 0 = decide (t % 2 = 1))
include alt

/-- Within ten steps of any trap state, there is a fresh event. -/
theorem soon (t a : Nat) (ht : InTrap x t a) :
    ∃ k : Nat, k ≤ 10 ∧ InTrap x (t+k) 0 ∧ ev x (t+k) = true := by
  apply Classical.byContradiction; intro h
  have run : ∀ k : Nat, k ≤ 10 → InTrap x (t+k) (a+k) := by
    intro k hk
    induction k with
    | zero => exact ht
    | succ k ih =>
      have next := (trap_step x alt (t+k) (a+k) (ih (by omega))).1
      cases e : ev x (t+k+1) with
      | false => rw [e] at next; exact next
      | true =>
        rw [e] at next
        exact False.elim (h ⟨k+1, hk, next, e⟩)
  have := (run 10 (by decide)).1
  omega

/- Transport a hit back through the Rule 30 light cone. -/
omit alt in
theorem ancestor (t k : Nat) (i : Int) (h : evo x (t+k) i = true) :
    ∃ j : Int, i-k ≤ j ∧ j ≤ i+k ∧ evo x t j = true := by
  induction k generalizing i with
  | zero => exact ⟨i, by omega, by omega, h⟩
  | succ k ih =>
    rw [← Nat.add_assoc, evo_succ] at h
    have parent : ∃ l : Int, i-1 ≤ l ∧ l ≤ i+1 ∧ evo x (t+k) l = true := by
      cases hl : evo x (t+k) (i-1) with
      | true => exact ⟨_,by omega,by omega,hl⟩
      | false =>
        cases hc : evo x (t+k) i with
        | true => exact ⟨_,by omega,by omega,hc⟩
        | false => exact ⟨i+1,by omega,by omega,by simpa [hl,hc] using h⟩
    obtain ⟨l, hl, hu, he⟩ := parent
    obtain ⟨j,hj,hk,hv⟩ := ih l he
    exact ⟨j,by omega,by omega,hv⟩

/-- Includes entry between events. No support restriction on the right. -/
theorem entry (t a : Nat) (ht : InTrap x t a) :
    ∃ j : Int, -140 ≤ j ∧ j ≤ -110 ∧ evo x t j = true := by
  obtain ⟨k,hk,hb,he⟩ := soon x alt t a ht
  obtain ⟨d,hd,hn,h⟩ := depth130 x alt _ _ hb he
  obtain ⟨j,hj,hu,hv⟩ := ancestor x t k _ h
  exact ⟨j,by omega,by omega,hv⟩

/-- The remaining uniform certificate condition would exclude every finite left half. -/
theorem exclude_of_unbounded
    (cert : ∀ w : Nat, ∃ n : Nat, (words n).all (hit w n 0) = true)
    (W : Nat) (hz : ∀ j : Int, j < -(W : Int) → x j = false)
    (t a : Nat) (ht : InTrap x t a) : False := by
  obtain ⟨k,_,hb,he⟩ := soon x alt t a ht
  obtain ⟨n,hn⟩ := cert (W+t+k)
  obtain ⟨d,hd,_,h⟩ := depth x alt _ _ n _ hb he hn
  obtain ⟨j,_,hu,hv⟩ := ancestor x 0 (t+k) (-(d : Int)) (by simpa using h)
  change x j = true at hv
  rw [hz j (by omega)] at hv
  contradiction

#print axioms entry
#print axioms exclude_of_unbounded
end LeftTrap
