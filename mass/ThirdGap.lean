import HeaderDeadline
import OuterResidual
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint Repeat84 Continuation
open MixedClock FiniteTransfer
namespace CountLift.Header
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

def Complete (Y t : Nat) := readBit Y t=false ∧ gap Y t=10 ∧ readBit Y (t+10)=false

theorem after {r b c Y t : Nat} (tip : b∈tips) (fit : Fits b c)
    (top : Y >>> (r+50)=iterR 50 c) (z : readBit Y t=false)
    (s : SurvivesTo Y (r+3854+2*t)) :
    ∃ u, t≤u ∧ u+10<r+3854+2*t ∧ Complete Y u := by
  obtain ⟨i,l,h,g,_⟩ := next_after_reset tip fit top z s
  rw [reading] at h
  unfold gap at g
  rw [reading,← Nat.add_assoc] at g
  have e : gap Y (t+i)=10 := g
  have endZero := reset (survivesTo_mono (by omega) s) h
  rw [e] at endZero
  exact ⟨_,by omega,by omega,h,e,endZero⟩

theorem third {r b c Y j : Nat} (tip : b∈tips) (fit : Fits b c)
    (top : Y >>> (r+50)=iterR 50 c)
    (z : readBit Y j=false) (ten : gap Y j=10)
    (s : SurvivesTo Y (r+3874+2*j)) :
    ∃ u, j+10≤u ∧ u+10<r+3874+2*j ∧ Complete Y u := by
  have e := reset (survivesTo_mono (by omega) s) z
  rw [ten] at e
  rw [show r+3874+2*j=r+3854+2*(j+10) by omega] at s ⊢
  exact after tip fit top e s

open Run

def TwoMore (Y r W : Nat) := ∃ j u, j+6<W ∧
    (∀ i, i<j+6 → readBit Y (16+i)=clock i) ∧ Complete Y (16+j) ∧
    26+j≤u ∧ u+10<r+3906+2*j ∧ Complete Y u

theorem mixed_deadline {r b c Y W : Nat} (tip : b∈tips) (fit : Fits b c)
    (top : Y >>> (r+50)=iterR 50 c) (cut : W≤r+34)
    (second : FirstTen.NextTen (iter F 16 Y) W)
    (s : SurvivesTo Y (3*r+3960)) : TwoMore Y r W := by
  obtain ⟨j,l,z,g,p⟩ := second
  rw [reading] at z
  unfold gap at g
  rw [reading,← Nat.add_assoc] at g
  have e : gap Y (16+j)=10 := g
  have endZero := reset (survivesTo_mono (by omega) s) z
  rw [e] at endZero
  obtain ⟨u,lo,hi,h⟩ := third tip fit top z e (survivesTo_mono (by omega) s)
  exact ⟨j,u,l,fun i a => (reading _ _ _).symm.trans (p i a),⟨z,e,endZero⟩,by omega,by omega,h⟩

theorem third_iff : MassDiverges ↔ ∀ b∈tips, ∀ c, Fits b c → ∀ p, p<16 → ∀ M,
    ∃ m H, M≤m ∧ ∀ Y : Nat, Y >>> (level p m+50)=iterR 50 c →
      Y%2^22=0x364116 → TwoMore Y (level p m) (span m) → ¬SurvivesTo Y H := by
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
  apply residual_iff.mpr
  intro b tip c fit p hp M
  obtain ⟨m,H,l,cut⟩ := test b tip c fit p hp M
  refine ⟨m,H+(3*level p m+3960),l,?_⟩
  intro Y top low second s
  have a := levels hp m
  exact cut Y top low (mixed_deadline tip fit top (by omega) second
    (survivesTo_mono (by omega) s)) (survivesTo_mono (by omega) s)

#print axioms third
#print axioms mixed_deadline
#print axioms third_iff
end CountLift.Header
