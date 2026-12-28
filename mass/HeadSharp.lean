import HeadDispatch
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Frame80 MassFrontier Repeat84
namespace HeadOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 2048

/-- Advance a cropped right tail while removing whole 84-bit waves. -/
def walk (b : Nat) : Nat → Nat → Nat
  | 0, x => x % 2^b
  | m+1, x => walk b m (next (x % 2^b))

theorem reaches (m x b : Nat) :
    SurvivesTo (rep wave (m+1) x) (84*(m+1)+b) ↔
      SurvivesTo (rep wave 1 (walk b m x)) (84+b) := by
  induction m generalizing x with
  | zero =>
    change SurvivesTo (join 84 wave x) (84+b) ↔ SurvivesTo (join 84 wave (x%2^b)) (84+b)
    rw [← survivesTo_mod_pow2,join_congr wave x (x%2^b) 84 b (by rw [Nat.mod_mod]),
      survivesTo_mod_pow2]
  | succ m ih =>
    rw [show 84*(m+1+1)+b=84+(84*(m+1)+b) by omega,step_ok _ _ _ (by omega),walk]
    have e := rep_congr wave (next x) (next (x%2^b)) (m+1) b
      (next_congr (by rw [Nat.mod_mod]))
    rw [← survivesTo_mod_pow2,e,survivesTo_mod_pow2,ih]

def second : Nat := 1101337690433202424432760815348
theorem late : SurvivesTo (full 236 (tip 21 second)) (1102+84*236+21+18) := by
  rw [show 1102+84*236+21+18 = 74+(84*(247+1)+59) by decide,
    startFull _ _ _ (by decide)]
  apply (reaches 247 _ 59).mpr
  unfold SurvivesTo
  decide +kernel

theorem realizes (m r h : Nat) (hi : r<84) :
    Pattern (full m (tip r h)) (1102+84*m+r) ∧
      full m (tip r h) >>> (1102+84*m+r)=h := by
  have e : seed m r % 2^(1102+84*m+r) = full m (tip r h) % 2^(1102+84*m+r) := by
    rw [show 1102+84*m+r=934+(84*(m+2)+r) by omega]
    apply join_congr
    apply rep_congr
    rw [tip,crop]
  refine ⟨⟨?_,?_⟩,?_⟩
  · have eq := congrArg (fun x => x % 2^80) e
    simp only [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : 80≤1102+84*m+r))] at eq
    exact eq.symm.trans (low80 m r)
  · intro i lt
    have eq := read_congr e (74+i) (by omega)
    unfold readBit at eq
    rw [iter_F_add,iter_F_add] at eq
    exact eq.symm.trans (clock_read m r _ hi lt)
  · rw [full,show 1102+84*m+r=934+(84*(m+2)+r) by omega,Nat.shiftRight_add,
      drop _ _ _ (by decide : base<2^934),high]

theorem sharp : ∃ q y : Nat, q=20947 ∧ y >>> q ∈ reps ∧ Pattern y q ∧
    SurvivesTo y (q+18) ∧ ¬SurvivesTo y (q+19) := by
  obtain ⟨p,h⟩ := realizes 236 21 second (by decide)
  have good : full 236 (tip 21 second) >>> (1102+84*236+21) ∈ reps := by
    rw [h]; decide
  exact ⟨1102+84*236+21,_,rfl,good,p,late,deadline (by decide) good p⟩
#print axioms sharp
end HeadOrbit
