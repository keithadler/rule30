import RepeatClock
import RepeatCheck
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins Frame80 PhaseStep MassFrontier
namespace Repeat84
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048

theorem join_lt {w a x n : Nat} (lo : a < 2^w) (hi : x < 2^n) :
    join w a x < 2^(w+n) := by
  have h := Nat.mul_le_mul_left (2^w) (show x+1 ≤ 2^n from hi)
  rw [Nat.mul_add,Nat.mul_one] at h
  rw [join,Nat.pow_add]
  omega

theorem rep_lt (m x r : Nat) (hi : x<2^r) :
    rep tile m x < 2^(84*m+r) := by
  induction m with
  | zero => simpa [rep] using hi
  | succ m ih =>
    rw [show 84*(m+1)+r=84+(84*m+r) by omega]
    exact join_lt (by decide : tile<2^84) ih

theorem size (m r : Nat) : seed m r < 2^(1102+84*m+r) := by
  rw [show 1102+84*m+r=934+(84*(m+2)+r) by omega]
  exact join_lt (by decide : base<2^934)
    (rep_lt _ _ _ (Nat.mod_lt _ (Nat.pow_pos (by decide))))

/-- Only six zeros beyond the periodic trace are needed. -/
theorem deadline {n y : Nat} (big : 1102≤n) (odd : n%2=1)
    (pref : Pattern y n) (gap : y%2^(n+6)=y%2^n) :
    SurvivesTo y n ∧ ¬SurvivesTo y (n+6) := by
  let m := (n-1102)/84
  let r := (n-1102)%84
  have eq : n=1102+84*m+r := by unfold m r; omega
  have hi : r<84 := by unfold r; omega
  obtain ⟨s,c⟩ := allOdd r hi (by omega)
  have a := unique_prefix (m:=m) hi (by rw [← eq]; exact pref)
  rw [Nat.mod_eq_of_lt (size m r),← eq] at a
  have b := bound r s c m
  rw [← eq] at b
  rw [← survivesTo_mod_pow2 y n,← survivesTo_mod_pow2 y (n+6),gap,a]
  exact b

theorem unmatched_deadline {k y : Nat} (big : 1283≤k) (odd : k%2=1)
    (pre : Pattern y (k-180)) (edge : y >>> (k-180) = PhaseCone.h*2^81) :
    NewCase k PhaseCone.h y ∧ SurvivesTo y (k-180) ∧ ¬SurvivesTo y (k-174) := by
  let n := k-180
  have eq : y=join n (y%2^n) (PhaseCone.h*2^81) := by
    conv => lhs; rw [split y n,show y >>> n = _ from edge]
  have e : y%2^(n+6)=y%2^n := by
    conv => lhs; rw [eq]
    rw [show PhaseCone.h*2^81 = join 81 0 PhaseCone.h by simp [join,Nat.mul_comm],compose,
      clip _ _ _ 0 _ (by omega)]
    simp only [join,Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt
      (Nat.lt_of_lt_of_le (Nat.mod_lt y (Nat.pow_pos (by decide : 0<2)))
        (Nat.pow_le_pow_right (by decide) (by omega : n≤n+6)))]
  obtain ⟨live,dead⟩ := deadline (n:=n) (by unfold n; omega) (by unfold n; omega) pre e
  have top : 2^180 ≤ PhaseCone.h*2^81 ∧ PhaseCone.h*2^81 < 2^181 := by decide +kernel
  have lo : 2^k ≤ y := by
    conv => rhs; rw [eq]
    have a := Nat.mul_le_mul_left (2^n) top.1
    rw [← Nat.pow_add,show n+180=k by unfold n; omega] at a
    exact Nat.le_trans a (Nat.le_add_left _ _)
  have hi : y < 2^(k+1) := by
    rw [show k+1=n+181 by unfold n; omega,Nat.pow_add,Nat.mul_comm]
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2))).mp
    rw [← Nat.shiftRight_eq_div_pow,show y >>> n = _ from edge]; exact top.2
  have nz : y≠0 := by have := Nat.pow_pos (n:=k) (by decide : 0<2); omega
  have row : Row k PhaseCone.h y := by
    refine ⟨hi,nz,(Nat.log2_eq_iff nz).mpr ⟨lo,hi⟩,pre.1,?_⟩
    rw [show k-99=n+81 by unfold n; omega,Nat.shiftRight_add,show y >>> n = _ from edge]
    decide +kernel
  have miss : found (k-8) PhaseCone.h y = false := by
    rw [show k-8=(n-8)+180 by unfold n; omega]
    exact PhaseCone.obstruction (by rw [Nat.sub_add_cancel (by unfold n; omega : 8≤n)]; exact edge)
  refine ⟨⟨row,miss,?_⟩,live,by rw [show k-174=n+6 by unfold n; omega]; exact dead⟩
  intro large deep
  have m := forced_match (k := k-8) (h := PhaseCone.h) (y := y) (by omega)
    (by rw [Nat.sub_add_cancel (by omega : 8≤k)]; exact row)
    (by rw [Nat.sub_add_cancel (by omega : 8≤k)]; exact deep)
    (survivesTo_mono (by unfold n; omega) live)
  rw [miss] at m
  exact Bool.false_ne_true m

#print axioms deadline
#print axioms unmatched_deadline
end Repeat84

namespace Repeat84
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048
theorem realized (k : Nat) (big : 1283≤k) (odd : k%2=1) :
    ∃ y, Pattern y (k-180) ∧ y >>> (k-180) = PhaseCone.h*2^81 ∧
      NewCase k PhaseCone.h y ∧ SurvivesTo y (k-180) ∧ ¬SurvivesTo y (k-174) := by
  let n := k-180
  let m := (n-1102)/84
  let r := (n-1102)%84
  have eq : n=1102+84*m+r := by unfold m r n; omega
  have hi : r<84 := by unfold r; omega
  let y := join n (seed m r) (PhaseCone.h*2^81)
  have small : seed m r < 2^n := by rw [eq]; exact size m r
  have edge : y >>> n = PhaseCone.h*2^81 := drop _ _ _ small
  have modEq : y % 2^n = seed m r % 2^n := crop _ _ _
  have pre : Pattern y n := by
    constructor
    · have dvd := Nat.pow_dvd_pow 2 (by unfold n; omega : 80≤n)
      rw [← Nat.mod_mod_of_dvd _ dvd,modEq,Nat.mod_mod_of_dvd _ dvd,low80]
    · intro i lt
      have a := read_congr modEq (74+i) (by omega)
      unfold readBit at a
      rw [iter_F_add,iter_F_add] at a
      exact a.trans (clock_read m r i hi (by omega))
  exact ⟨y,pre,edge,unmatched_deadline big odd pre edge⟩

theorem forced_bit {n y : Nat} (big : 1102≤n) (odd : n%2=1)
    (p : Pattern y n) (s : SurvivesTo y (n+6)) : y / 2^n % 64 ≠ 0 := by
  intro h
  apply (deadline big odd p _).2 s
  rw [Nat.pow_add,Nat.mod_mul,show (2:Nat)^6=64 by decide,h]
  simp
#print axioms realized
#print axioms forced_bit
end Repeat84
