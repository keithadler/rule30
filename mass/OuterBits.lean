import OuterFloor
import SavingFloor
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint FiniteTransfer Continuation
namespace CountLift.Header

def start := block6++block10

theorem legalStart : Blocks start := .six (.ten .empty)

theorem bits (Y : Nat) : trace Y 22=start++block6 ↔ Y%2^22=0x364116 := by
  have check : trace 0x364116 22=start++block6 := by decide +kernel
  rw [←check,(trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1,
    Nat.mod_eq_of_lt (by decide : 0x364116 < 2^22)]

/-- The entire inverse tree is automatic for these two headers. Only
the survival of the row with the fixed low bits needs testing. -/
theorem bits_iff : MassDiverges ↔ ∀ b∈tips, ∀ c, Fits b c → ∀ p, p<16 → ∀ M,
    ∃ r H, M≤r ∧ r%16=p ∧ r+50<H ∧ ∀ Y : Nat,
      Y >>> (r+50)=iterR 50 c → Y%2^22=0x364116 → ¬ SurvivesTo Y H := by
  constructor
  · intro md b tip c fit p hp M
    let r := 16*M+p
    obtain ⟨H,ok⟩ := stabilize ((iterR 50 c+1)*2^(r+50))
    refine ⟨r,H+(r+51),by unfold r;omega,by unfold r;omega,by omega,?_⟩
    intro Y top _ s
    obtain ⟨T,dead⟩ := finite_seeds_terminate_iff_mass_diverges.mpr md Y
    apply dead
    refine ok Y ?_ (survivesTo_mono (by omega) s) T
    rw [Nat.shiftRight_eq_div_pow] at top
    exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mp (by omega)
  intro test
  apply mass_iff.mpr
  intro b tip c fit p hp M
  obtain ⟨r,H,l,e,_,cut⟩ := test b tip c fit p hp M
  exact ⟨r,H,start,l,e,legalStart,rfl,fun Y h t => cut Y h ((bits Y).mp t)⟩

#print axioms bits
#print axioms bits_iff
end CountLift.Header
