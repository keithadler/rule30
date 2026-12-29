import DeepReset
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
namespace DiagonalLedger
set_option maxHeartbeats 2000000

theorem whiteLocal (X t : Nat) :
    white (iter F t X) = white (iter F t (X%2^(10+t))) := by
  have h (Y : Nat) : white (Y%2^10) = white Y := by
    unfold white
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]; rfl
  rw [←h (iter F t X),iter_F_mod_pow2,h]

def tree (H : Nat) : Nat → Nat → Nat → Bool
  | 0, _, x => hit (F x) H
  | n+1, t, x => white (iter F t x) ||
    (tree H n (t+1) x && tree H n (t+1) (x+2^(10+t)))

theorem splitBit (X w : Nat) :
    X%2^(w+1)=X%2^w ∨ X%2^(w+1)=X%2^w+2^w := by
  let q := X%2^(w+1)
  have h : q%2^w=X%2^w := Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega))
  have l : q<2^w*2 := by rw [←Nat.pow_succ];exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  change q=_ ∨ q=_
  by_cases a : q<2^w
  · exact .inl ((Nat.mod_eq_of_lt a).symm.trans h)
  rw [Nat.mod_eq_sub_mod (by omega : 2^w≤q),Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem treeSound {X H n t : Nat} (pos : 0<t) (bound : t+n≤H)
    (small : X<2^(10+t+n)) (ok : tree H n t (X%2^(10+t))=true) :
    ∃ j, 0<j ∧ j≤H ∧ white (iter F j X)=true := by
  induction n generalizing t with
  | zero =>
    rw [Nat.add_zero] at small
    rw [tree,Nat.mod_eq_of_lt small] at ok
    obtain ⟨i,l,p⟩ := (hit_iff _ _).mp ok
    exact ⟨1+i,by omega,by omega,by rw [iter_F_add];exact p⟩
  | succ n ih =>
    rw [tree,Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with h|⟨a,b⟩
    · exact ⟨t,pos,by omega,by rw [whiteLocal];exact h⟩
    apply ih (t:=t+1) (by omega) (by omega) (by rwa [show 10+(t+1)+n=10+t+(n+1) by omega])
    rcases splitBit X (10+t) with h|h
    · rw [show 10+(t+1)=10+t+1 by omega,h];exact a
    rw [show 10+(t+1)=10+t+1 by omega,h];exact b

#print axioms treeSound
end DiagonalLedger
