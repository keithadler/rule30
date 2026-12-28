import TenUniform
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Repeat84 Endpoint WaveReturn
namespace FirstTen
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

def peak := endBits 5 (EndpointBand.band[14]! >>> 1865)
theorem repeat_peak (a : Nat) :
    iter next (4096*a+2024) (rim peak) % 2^36=13892002070 := by
  have cyc : safeCycle 36 4096 (rim peak)=true := peakCycle
  simp only [safeCycle,Bool.and_eq_true,decide_eq_true_eq] at cyc
  have loop : iter next (4096*a) (rim peak)%2^36=rim peak%2^36 := by
    induction a with
    | zero => rfl
    | succ a ih =>
      rw [Nat.mul_succ,WaveReturn.add]
      have e := (segment (n:=4096) (by rw [cyc.2]) _ ih).1
      rwa [cyc.2] at e
  rw [WaveReturn.add]
  have start : rim peak%2^36=1608720662 := by decide +kernel
  have h := (segment (n:=2024) (by rw [peakPath.valid]) _ (loop.trans start)).1
  rwa [peakPath.valid] at h

theorem peak_live (a : Nat) :
    SurvivesTo (rep wave (4096*a+2024+1) (rim peak)) (84*(4096*a+2024)+(84+35)) := by
  rw [strip]
  have e := repeat_peak a
  have low : iter next (4096*a+2024) (rim peak)%2^35=13892002070%2^35 := by
    rw [← e, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 35≤36))]
  have g := rep_congr wave _ _ 1 35 low
  rw [← survivesTo_mod_pow2,g,survivesTo_mod_pow2]
  unfold SurvivesTo
  decide +kernel

theorem peak_low (m : Nat) : family m peak%2^(boundary m+5)=family (m+1) 0%2^(boundary m+5) := by
  have e : peak%2^5=rep unit84 1 0%2^5 := by decide +kernel
  unfold family
  rw [boundary,show m+1+4=1+(m+4) by omega,repAdd unit84 1 (m+4),Nat.add_assoc 2186]
  exact join_congr lead _ _ 2186 _ (rep_congr unit84 _ _ (m+4) _ e)

theorem optimal (a : Nat) :
    let q := 170275+344064*a
    ∃ y, y >>> q ∈ deepTips ∧ trace y 166=introWord ∧ ClockAfter y q ∧
      SurvivesTo y (q+26) ∧ ¬SurvivesTo y (q+27) := by
  intro q
  let m := 4096*a+1997
  let y := family m peak
  have eq : q=boundary m+5 := by unfold q boundary m;omega
  have tip : y >>> q ∈ deepTips := by
    unfold y
    rw [eq,Nat.shiftRight_add,FirstTen.high,peak,endBits,
      Repeat84.drop _ _ _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))]
    exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr rfl))
  have tr : trace y 166=introWord := initial _ _
  have post : ClockAfter y q := by
    have lo : y%2^q=family (m+1) 0%2^q := by
      rw [eq]
      exact peak_low m
    intro i h
    have g := read_congr lo (166+i) (by omega)
    unfold readBit at g
    rw [iter_F_add,iter_F_add] at g
    exact g.trans (low_clock (m+1) 0 i (by rw [eq,boundary_eq] at h;omega))
  refine ⟨y,tip,tr,post,?_,uniform (by unfold q;omega) tip tr post⟩
  rw [show q+26=166+(84*(4096*a+2024)+(84+35)) by unfold q;omega]
  exact (FirstTen.start_ok m peak _ (by omega)).mpr (peak_live a)
#print axioms optimal
end FirstTen
