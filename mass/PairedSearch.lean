import PairedTiles
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Endpoint MassFrontier Repeat84
namespace Paired
variable (p : Bool)
def finalH (p : Bool) := 364-ticks p
set_option maxHeartbeats 4000000

def Cover (n : Nat) (xs : List Nat) := ∀ x, SurvivesTo (small p x) (span p+n) → x%2^n∈xs

theorem base : Cover p 0 [0] := by intro x _; simp [Nat.mod_one]

def test (n : Nat) (xs ys : List Nat) := xs.all fun a => [a,a+2^n].all fun x =>
    decide (x∈ys) || !(accept (trace (small p x) (span p+(n+1))))

theorem grow {n xs ys} (c : Cover p n xs) (check : test p n xs ys=true) : Cover p (n+1) ys := by
  intro x s
  have prior := c x (survivesTo_mono (by omega) s)
  let z := x%2^(n+1)
  have lt : z<2^n*2 := by rw [← Nat.pow_succ]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  have rem : z%2^n=x%2^n := Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
  have mem : z∈[x%2^n,x%2^n+2^n] := by
    rw [← rem]
    by_cases h : z<2^n
    · simp [Nat.mod_eq_of_lt h]
    have l : z-2^n<2^n := by omega
    have f : z%2^n=z-2^n := by
      conv => lhs; rw [← Nat.sub_add_cancel (Nat.le_of_not_gt h),Nat.add_mod_right,Nat.mod_eq_of_lt l]
    exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr (by omega)))
  have chk := List.all_eq_true.mp (List.all_eq_true.mp check _ prior) _ mem
  have ok : SurvivesTo (small p z) (span p+(n+1)) :=
    (small_iff (a:=p) (x:=x) (z:=z) (n:=n+1) (by unfold z;rw [Nat.mod_mod])).mp s
  unfold SurvivesTo at ok
  rw [ok] at chk
  simpa using chk

def noEnd (n : Nat) (xs : List Nat) := xs.all fun x => deepTips.all fun b =>
  !(accept (trace (small p (join n x b)) (finalH p)))

def Dead (n : Nat) := ∀ x, x >>> n ∈ deepTips → ¬SurvivesTo (small p x) (finalH p)

theorem close {n xs} (hi : span p+n≤finalH p) (c : Cover p n xs) (ok : noEnd p n xs=true) : Dead p n := by
  intro x b s
  have low := c x (survivesTo_mono (by omega) s)
  have a := List.all_eq_true.mp (List.all_eq_true.mp ok _ low) _ b
  rw [← Repeat84.split] at a
  unfold SurvivesTo at s
  simp [s] at a
#print axioms close
end Paired
