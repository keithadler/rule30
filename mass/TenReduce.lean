import TenTiles
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier Repeat84
namespace FirstTen
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

def boundary (m : Nat) := 2186+84*(m+4)
def ClockAfter (y n : Nat) := ∀ i, i<n-166 → readBit (iter F 166 y) i=clock i

theorem boundary_eq (m : Nat) : boundary m=166+84*(m+28)+4 := by unfold boundary;omega

theorem high (m x : Nat) : family m x >>> boundary m=x := by
  have a (n : Nat) : rep unit84 n x >>> (84*n)=x := by
    induction n with
    | zero => simp [rep]
    | succ n ih =>
      rw [show 84*(n+1)=84+84*n by omega,Nat.shiftRight_add,rep,
        Repeat84.drop _ _ _ (by decide : unit84<2^84),ih]
  rw [family,boundary,Nat.shiftRight_add,Repeat84.drop _ _ _ (by decide : lead<2^2186),a]

theorem identify {m y : Nat} (tr : trace y 166=introWord)
    (post : ClockAfter y (boundary m)) : y=family m (y >>> boundary m) := by
  let z := family m (y >>> boundary m)
  have eq : y%2^(boundary m)=z%2^(boundary m) := by
    apply (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mp
    rw [boundary_eq,show 166+84*(m+28)+4=166+(84*(m+28)+4) by omega,
        trace_add,trace_add z,tr,initial]
    congr 1
    apply List.ext_getElem
    · simp [trace_length]
    intro i h _
    rw [trace_length] at h
    rw [trace_getElem _ _ _ h,trace_getElem _ _ _ h]
    exact (post i (by rw [boundary_eq];omega)).trans (low_clock m _ i h).symm
  have top : z >>> boundary m=y >>> boundary m := high _ _
  change y=z
  exact (Repeat84.split y (boundary m)).trans (by
    rw [eq,← top]; exact (Repeat84.split z (boundary m)).symm)

theorem start_ok (m x H : Nat) (pos : 0<H) :
    SurvivesTo (family m x) (166+H) ↔ SurvivesTo (rep wave (m+28) (rim x)) H := by
  have l : family m x % 2^166=lead%2^166 := by
    unfold family
    rw [clip 2186 _ _ 0 166 (by decide),join,Nat.mul_zero,Nat.add_zero]
  apply tail_swap l _ (turn m x) _ H pos
  · intro w; rfl
  rw [show m+28=(m+27)+1 by omega,rep,join,Nat.testBit_zero,Nat.add_mod,Nat.mul_mod]
  simp [wave]

theorem small_congr {x z n : Nat} (eq : x%2^n=z%2^n) :
    small x%2^(88+n)=small z%2^(88+n) := by
  have e := rep_congr unit84 _ _ 4 n eq
  rw [show 84*4+n=(4+n)+166+166 by omega] at e
  have v : rim x%2^(4+n)=rim z%2^(4+n) := localR e
  rw [show 88+n=84*1+(4+n) by omega]
  exact rep_congr _ _ _ _ _ v

theorem small_iff {x z n : Nat} (eq : x%2^n=z%2^n) :
    SurvivesTo (small x) (88+n) ↔ SurvivesTo (small z) (88+n) := by
  rw [← survivesTo_mod_pow2,small_congr eq,survivesTo_mod_pow2]

def copies (a : Nat) := 2^45*(a+1)-27
def cut (a : Nat) := boundary (copies a)
theorem length (a : Nat) : cut a=84*(2^45*(a+1))+254 := by
  unfold cut copies boundary
  simp only [show (2:Nat)^45=35184372088832 by decide];omega

theorem shrink (a x : Nat) {H : Nat} (lo : 84≤H) (hi : H≤129) :
    SurvivesTo (family (copies a) x) (cut a-88+H) ↔ SurvivesTo (small x) H := by
  let n := 2^45*(a+1)
  have size : copies a+28=n+1 := by
    unfold copies n
    simp only [show (2:Nat)^45=35184372088832 by decide];omega
  rw [show cut a-88+H=166+(84*n+H) by rw [length]; unfold n;omega,
    start_ok _ _ _ (by omega),size]
  have e : trace (iter F (84*n) (rep wave (n+1) (rim x))) H=trace (small x) H := by
    have h := congrArg (List.take H) (WaveReturn.tail_trace 45 a.succ (rim x))
    rw [trace_take _ _ _ (by omega),trace_take _ _ _ (by omega)] at h
    exact h
  have eq : iter F (84*n) (rep wave (n+1) (rim x))=rep wave 1 (iter next n (rim x)) :=
    WaveReturn.evolve _ _
  rw [eq] at e
  have st := WaveReturn.strip n (rim x) (H-84)
  rw [Nat.add_sub_of_le lo] at st
  rw [st]
  unfold SurvivesTo
  rw [e]
#print axioms identify
#print axioms shrink
end FirstTen
