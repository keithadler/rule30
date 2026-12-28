import BasinSize
namespace CountLift
attribute [local irreducible] capacity
theorem grow (d : Nat) : capacity (d+8)+1≤5*(capacity d+1) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases small : d<5
    · rw [lookup (d+8) (by omega),lookup d (by omega)]
      rcases (show d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    have a := ih (d-3) (by omega)
    have b := ih (d-5) (by omega)
    rw [capacity_eq (d+8),capacity_eq d,ite_eq_left (by omega : 3≤d+8),
      ite_eq_left (by omega : 5≤d+8),ite_eq_left (by omega : 3≤d),
      ite_eq_left (by omega : 5≤d),show d+8-3=d-3+8 by omega,show d+8-5=d-5+8 by omega]
    omega

private theorem iterate_bound (d r a : Nat) (h : capacity d=a) :
    capacity (d+8*r)+1≤5^r*(a+1) := by
  induction r with
  | zero => rw [Nat.mul_zero,Nat.add_zero d,h,Nat.pow_zero,Nat.one_mul];exact Nat.le_refl _
  | succ r ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,Nat.pow_succ',Nat.mul_assoc]
    exact Nat.le_trans (grow _) (Nat.mul_le_mul_left 5 ih)

theorem trailing_cap (r : Nat) :
    capacity (240+8*r)+1≤5^r*4738217889020654369 :=
  iterate_bound 240 r _ root_size
end CountLift
