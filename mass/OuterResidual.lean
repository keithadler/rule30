import OuterLate
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier Adjacent Frame80 Endpoint FiniteTransfer Continuation
namespace CountLift.Header.Run

/-- Only endpoints with a second ten-step gap visible in the free portion remain. -/
theorem residual_iff : MassDiverges ↔ ∀ b∈tips, ∀ c, Fits b c → ∀ p, p<16 → ∀ M,
    ∃ m H, M≤m ∧ ∀ Y : Nat, Y >>> (level p m+50)=iterR 50 c →
      Y%2^22=0x364116 → FirstTen.NextTen (iter F 16 Y) (span m) → ¬SurvivesTo Y H := by
  constructor
  · intro md b tip c fit p hp M
    obtain ⟨H,ok⟩ := stabilize ((iterR 50 c+1)*2^(level p M+50))
    refine ⟨M,H,Nat.le_refl _,?_⟩
    intro Y top _ _ s
    obtain ⟨T,dead⟩ := finite_seeds_terminate_iff_mass_diverges.mpr md Y
    apply dead
    refine ok Y ?_ s T
    rw [Nat.shiftRight_eq_div_pow] at top
    exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mp (by omega)
  intro test
  apply bits_iff.mpr
  intro b tip c fit p hp M
  obtain ⟨m,H,l,cut⟩ := test b tip c fit p hp M
  have a := levels hp m
  refine ⟨level p m,H+(span m+82),by omega,a.2.1,by omega,?_⟩
  intro Y top low s
  exact cut Y top low (endpoint tip fit hp top low (survivesTo_mono (by omega) s))
    (survivesTo_mono (by omega) s)

#print axioms residual_iff
end CountLift.Header.Run
