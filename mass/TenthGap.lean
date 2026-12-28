import DeepPrefix
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint Repeat84 Continuation
open MixedClock
namespace CountLift.Header.Deep
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

open Run FiniteTransfer

def index (p m : Nat) := level p (m+1)-80

theorem sizes {p : Nat} (hp : p<16) (m : Nat) :
    m+102≤index p m ∧ index p m%16=p ∧
    Run.span (m+1)+32≤index p m+50+96 ∧ index p m+50+96≤Run.span (m+1)+47 := by
  have h := levels hp (m+1)
  have big : m+216≤Run.span (m+1) := by
    unfold Run.span
    simp only [show (2:Nat)^66=73786976294838206464 by decide]
    omega
  unfold index
  omega

def Tenth (Y W : Nat) := ∃ j, j+6<W ∧ Complete Y (96+j) ∧
    ∀ i, i<j+6 → readBit Y (96+i)=clock i

theorem tenth {Y b c p m : Nat} (tip : b∈tips) (fit : Fits b c) (hp : p<16)
    (top : Y >>> (index p m+50)=iterR 50 c) (low : Y%2^102=code)
    (live : SurvivesTo Y (Run.span (m+1)+162)) : Tenth Y (Run.span (m+1)) := by
  have a := sizes hp m
  obtain ⟨j,l,z,g,h⟩ := force tip fit top (by decide) a.2.2.1 a.2.2.2
    (observations low).2.1 (by rwa [show 96+(Run.span (m+1)+66)=Run.span (m+1)+162 by omega])
  rw [reading] at z
  unfold gap at g
  rw [reading,← Nat.add_assoc] at g
  have e : gap Y (96+j)=10 := g
  have close := reset (survivesTo_mono (by omega) live) z
  rw [e] at close
  exact ⟨j,l,⟨z,e,close⟩,fun i hi => (reading _ _ _).symm.trans (h i hi)⟩

theorem tenth_iff : MassDiverges ↔ ∀ b∈tips, ∀ c, Fits b c → ∀ p, p<16 → ∀ M,
    ∃ m H, M≤m ∧ ∀ Y : Nat, Y >>> (index p m+50)=iterR 50 c →
      Y%2^102=code → Tenth Y (Run.span (m+1)) → ¬SurvivesTo Y H := by
  constructor
  · intro md b tip c fit p hp M
    obtain ⟨H,ok⟩ := stabilize ((iterR 50 c+1)*2^(index p M+50))
    refine ⟨M,H,Nat.le_refl _,?_⟩
    intro Y top _ _ s
    obtain ⟨T,dead⟩ := finite_seeds_terminate_iff_mass_diverges.mpr md Y
    apply dead
    refine ok Y ?_ s T
    rw [Nat.shiftRight_eq_div_pow] at top
    exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mp (by omega)
  intro test
  apply finite_seeds_terminate_iff_mass_diverges.mp
  intro y
  apply Classical.byContradiction
  intro bad
  have live : Immortal y := fun H => Classical.byContradiction (fun e => bad ⟨H,e⟩)
  obtain ⟨b,tip,c,p,fit,hp,f⟩ := prescribed live
  obtain ⟨m,H,late,a⟩ := test b tip c fit p hp (y.log2+27765)
  have bounds := sizes hp m
  obtain ⟨Y,top,low,s⟩ := f (index p m) (by omega) bounds.2.1
  exact a Y top low (tenth tip fit hp top low (s _)) (s H)
#print axioms tenth
#print axioms tenth_iff
end CountLift.Header.Deep
