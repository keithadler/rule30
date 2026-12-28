import OuterResidual
import TenFrontier
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier Adjacent Frame80 Endpoint FiniteTransfer Continuation
open ParallelTrace PackedHeads Repeat84 WaveReturn
namespace CountLift.Header.Run
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 8192
open MixedClock

theorem window (M : Nat) :
    ∃ k, M≤k ∧ ∀ r, k≤r → r<k+16 → ∀ b∈tips, ∀ c, Fits b c → ∀ Y : Nat,
      Y >>> (r+50)=iterR 50 c →
      (∀ t, t<k+34 → readBit Y (16+t)=clock t) → ¬SurvivesTo Y (k+116) := by
  have base : M≤span M-34 ∧ 34≤span M := by
    unfold span
    simp only [show (2:Nat)^66=73786976294838206464 by decide]
    omega
  refine ⟨span M-34,base.1,?_⟩
  intro r lo hi b tip c fit Y top six ok
  have z : readBit Y 16=false := by simpa [clock] using six 0 (by omega)
  obtain ⟨j,l,a,g,_⟩ := force (m:=M) tip fit top (by decide) (by omega) (by omega) z
    (survivesTo_mono (by omega) ok)
  rw [reading,six j (by omega)] at a
  have div : j%6=0 := by apply Classical.byContradiction;intro bad; simp [clock,bad] at a
  unfold gap at g
  rw [reading,six _ (by omega),show clock (j+6)=false by simp [clock,div]] at g
  contradiction
#print axioms window
end CountLift.Header.Run
