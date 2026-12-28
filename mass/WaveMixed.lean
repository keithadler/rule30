import WaveRange
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Endpoint Repeat84
namespace WaveReturn
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def start (m : Nat) := 84*(2^85*m+1)

/-- Uniformly exclude all completions of the run, with up to 71 arbitrary
cells between it and the 1800-bit band. -/
theorem mixed {m y q : Nat} (l : start m≤q) (h : q≤start m+71)
    (tip : y >>> q∈bands) (same : ∀ t, t<start m → readBit y t=clock t) :
    ¬SurvivesTo y (start m+85) := by
  let j := 84*(2^85*m)
  have e : start m=j+84 := by unfold start j;omega
  obtain ⟨x,eq⟩ : ∃ x, y=rep wave (2^85*m+1) x :=
    ⟨_,identify (by omega) same⟩
  rw [eq] at tip ⊢
  have b := high (2^85*m+1) x (q-start m)
  rw [show 84*(2^85*m+1)+(q-start m)=q by change start m+_=q;omega] at b
  rw [b] at tip
  rw [show start m+85=84*(2^85*m)+(84+85) by unfold start;omega,transfer]
  apply bounded (q:=84*1+(q-start m)) (by omega) (by omega)
  · rwa [high]
  exact fun i hi => wave_read 0 _ _ (by omega)

theorem arbitrarily_late (p M : Nat) (hp : p<16) :
    ∃ q, M≤q ∧ 158≤q ∧ q%16=p ∧ ∀ y, y >>> q∈bands →
      (∀ t, t<q-56 → readBit y t=clock t) →
      ¬SurvivesTo y (q+29) := by
  let m := M+1
  let q := start m+56+(p+4)%16
  have sz : M≤q ∧ 158≤q ∧ q%16=p ∧ start m+56≤q ∧ q≤start m+71 := by
    unfold q start m
    simp only [show (2:Nat)^85=38685626227668133590597632 by decide]; omega
  refine ⟨q,sz.1,sz.2.1,sz.2.2.1,?_⟩
  intro y tip same ok
  exact mixed (m:=m) (by omega) (by omega) tip (fun t l => same _ (by omega))
    (survivesTo_mono (by omega) ok)

def edgeX := 1076038970909337153814 + 2^71 * (ChainBand.band[14]!)

theorem sharp (m : Nat) :
    ∃ y, y >>> (start m+71) ∈ tips ∧ (∀ t, t<start m → readBit y t=clock t) ∧
      SurvivesTo y (start m+84) ∧ ¬SurvivesTo y (start m+85) := by
  let y := rep wave (2^85*m+1) edgeX
  have tip : y >>> (start m+71) ∈ tips := by
    unfold y start
    rw [high]
    decide +kernel
  have same : ∀ t, t<start m → readBit y t=clock t := wave_read _ _
  refine ⟨y,tip,same,?_,mixed (m:=m) (by omega) (by omega) (List.mem_append.mpr (.inl tip)) same⟩
  unfold y start
  rw [show 2^85*m=2^84*(2*m) by rw [← Nat.mul_assoc],
    show 84*(2^84*(2*m)+1)+84=84*(2^84*(2*m))+(84+84) by omega,transfer]
  decide +kernel
#print axioms arbitrarily_late
#print axioms sharp
end WaveReturn
