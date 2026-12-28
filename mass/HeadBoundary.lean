import HeadOrbit
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins Frame80 MassFrontier Repeat84
namespace HeadOrbit
set_option exponentiation.threshold 2048
set_option maxRecDepth 10000

theorem high (a r h : Nat) :
    rep tile a (tip r h) >>> (84*a+r) = h := by
  induction a with
  | zero =>
    rw [Nat.mul_zero,Nat.zero_add,rep,tip,drop _ _ _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))]
  | succ a ih =>
    rw [show 84*(a+1)+r=84+(84*a+r) by omega,Nat.shiftRight_add,rep,
        drop _ _ _ (by decide : tile<2^84),ih]

theorem identify {m r y h : Nat} (hi : r<84) (p : Pattern y (1102+84*m+r))
    (head : y >>> (1102+84*m+r)=h) : y = full m (tip r h) := by
  have e := unique_prefix hi p
  have eq : seed m r % 2^(1102+84*m+r) = full m (tip r h) % 2^(1102+84*m+r) := by
    rw [show 1102+84*m+r=934+(84*(m+2)+r) by omega]
    apply join_congr
    apply rep_congr
    rw [tip,crop]
  have top : full m (tip r h) >>> (1102+84*m+r)=h := by
    rw [full,show 1102+84*m+r=934+(84*(m+2)+r) by omega,Nat.shiftRight_add,
      drop _ _ _ (by decide : base<2^934),high]
  exact (Repeat84.split y (1102+84*m+r)).trans (by
    rw [e,eq,head.trans top.symm]; exact (Repeat84.split (full m (tip r h)) (1102+84*m+r)).symm)
end HeadOrbit
