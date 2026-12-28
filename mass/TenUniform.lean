import TenCases
import TenFrontier
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier Repeat84 Endpoint
namespace FirstTen
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

theorem partial_tile {y m r : Nat} (hi : r<84) (tr : trace y 166=introWord)
    (post : ClockAfter y (boundary m+r)) :
    y=family m (endBits r (y >>> (boundary m+r))) := by
  let b := y >>> (boundary m+r)
  let z := family m (endBits r b)
  have eq : y%2^(boundary m+r)=family (m+1) 0%2^(boundary m+r) := by
    apply (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mp
    rw [boundary_eq,show 166+84*(m+28)+4+r=166+(84*(m+28)+4+r) by omega,
        trace_add,trace_add (family (m+1) 0),tr,initial]
    congr 1
    apply List.ext_getElem
    · simp [trace_length]
    intro i h _
    rw [trace_length] at h
    rw [trace_getElem _ _ _ h,trace_getElem _ _ _ h]
    exact (post i (by rw [boundary_eq];omega)).trans (low_clock (m+1) 0 i (by omega)).symm
  have e : rep unit84 1 0%2^r=endBits r b%2^r := by
    rw [endBits,crop,Nat.mod_mod,rep,rep,join,Nat.mul_zero,Nat.add_zero]
  have low : y%2^(boundary m+r)=z%2^(boundary m+r) := by
    rw [eq]
    unfold z family boundary
    rw [show m+1+4=1+(m+4) by omega,repAdd unit84 1 (m+4),Nat.add_assoc]
    exact join_congr lead _ _ 2186 _ (rep_congr unit84 _ _ (m+4) _ e)
  have top : z >>> (boundary m+r)=b := by
    unfold z
    rw [Nat.shiftRight_add,FirstTen.high,endBits,Repeat84.drop _ _ _
      (Nat.mod_lt _ (Nat.pow_pos (by decide)))]
  change y=z
  exact (Repeat84.split y (boundary m+r)).trans (by
    change join _ _ b=z
    rw [low,← top]; exact (Repeat84.split z (boundary m+r)).symm)

theorem by_residue {y q : Nat} (wide : 2522≤q) (tip : y >>> q ∈ deepTips)
    (tr : trace y 166=introWord) (post : ClockAfter y q) : ¬SurvivesTo y (q+ceiling ((q-2522)%84) (y >>> q)) := by
  let m := (q-2522)/84
  let r := (q-2522)%84
  have hi : r<84 := by unfold r;omega
  have eq : q=boundary m+r := by unfold boundary m r;omega
  have id : y=family m (endBits r (y >>> q)) := by
    rw [eq] at post ⊢
    exact partial_tile hi tr post
  intro ok
  apply covered hi tip (m+27)
  apply (FirstTen.start_ok m _ _ (by omega)).mp
  let c := ceiling r (y >>> q)
  rw [← id,show 166+(84*(m+27)+(88+r+c))=q+c by unfold boundary at eq;omega]
  exact ok
theorem uniform {y q : Nat} (wide : 2522≤q) (tip : y >>> q ∈ deepTips)
    (tr : trace y 166=introWord) (post : ClockAfter y q) : ¬SurvivesTo y (q+27) :=
  fun ok => by_residue wide tip tr post (survivesTo_mono (by unfold ceiling;split <;> omega) ok)
#print axioms uniform
end FirstTen
