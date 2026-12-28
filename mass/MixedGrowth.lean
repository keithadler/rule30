import DensitySwing
import SharedPairFloor
import PairSpacing
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier Endpoint Continuation MixedClock GapBalance MarkerLift

namespace FactorGrowth
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 8192

/-- The start t is relative to Y, the row after the prescribed 10,10,6. -/
def Pass (Y t s : Nat) :=
  Variety (tens Y t) s ∨ Swing (tens Y t) s

def base (p m : Nat) := MarkerLift.width p m+4886

theorem small {p m b Z : Nat} (tip : b∈tips)
    (head : Z >>> MarkerLift.width p m=Continuation.marker b)
    (nz : iter F 26 Z≠0) : (iter F 26 Z).log2<base p m := by
  have band : iter F 26 Z >>> (MarkerLift.width p m+26)∈FifthBand.band := by
    rw [iter_F_shiftRight,head]
    have cert : FifthBand.band.all (fun u => decide (iterR 26 u∈FifthBand.band))=true :=
      by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp cert _ (heads tip).2.2.2.1)
  have top := List.all_eq_true.mp cert19 _ band
  rw [Bool.and_eq_true,decide_eq_true_eq] at top
  have cap := top.1
  rw [Nat.shiftRight_eq_div_pow] at cap
  have sz := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mp cap
  rw [← Nat.pow_add,← Nat.log2_lt nz] at sz
  unfold base;omega

def startScale (p m : Nat) := base p m
def budget (L : Nat) := 2*L+19010*L+1

/-- All eligible resets and all selected scales. A chosen L at least
base p m includes the end of the compulsory ten at scale base p m. -/
def Screen (p m Y L : Nat) :=
  ∀ t s, startScale p m≤s → s≤L → base p m+t≤2*s →
    readBit Y t=false → Pass Y t s

theorem screen {p m b Z L : Nat} (tip : b∈tips)
    (head : Z >>> MarkerLift.width p m=Continuation.marker b)
    (live : SurvivesTo (iter F 26 Z) (budget L)) :
    Screen p m (iter F 26 Z) L := by
  intro t s l h a z
  have large : 4≤s := by unfold startScale base at l;omega
  have nz : iter F 26 Z≠0 := by
    intro e
    have u := survivesTo_mono (by unfold budget;omega : 2≤budget L) live
    rw [e] at u
    exact (by decide +kernel : ¬SurvivesTo 0 2) u
  have := small tip head nz
  exact swing nz z large (by omega) (survivesTo_mono (by unfold budget;omega) live)

theorem compulsory {p m b Z j : Nat} (tip : b∈tips)
    (head : Z >>> MarkerLift.width p m=Continuation.marker b)
    (l : j+6<run (m+1)) (z : readBit (iter F 26 Z) (j+10)=false)
    (fail : ¬Pass (iter F 26 Z) (j+10) (base p m)) :
    ¬SurvivesTo (iter F 26 Z) (budget (base p m)) := by
  intro live
  apply fail
  exact screen tip head live (j+10) _ (Nat.le_refl _) (Nat.le_refl _)
    (by unfold base MarkerLift.width;omega) z

def Exclusion (p m b L H : Nat) := ∀ Z, Z >>> MarkerLift.width p m=Continuation.marker b →
    trace Z 26=fixedWord → Mixed (iter F 26 Z) (run (m+1)) H →
    Screen p m (iter F 26 Z) L → ¬SurvivesTo (iter F 26 Z) H

theorem reduce {p m b L H : Nat} (tip : b∈tips) (test : Exclusion p m b L H) :
    Exclude p m b (max H (budget L)) := by
  rintro Z head fixed ⟨j,l,z,g,past,finish,pair,all⟩ live
  exact test Z head fixed ⟨j,l,z,g,past,finish,pair,
    fun t lo hi => all t lo (by omega)⟩
    (screen tip head (survivesTo_mono (by omega) live)) (survivesTo_mono (by omega) live)

theorem mass_iff : MassDiverges ↔ ∀ b∈tips, ∀ p, p<16 → ∀ M,
    ∃ m L H, M≤m ∧ base p m≤L ∧ Exclusion p m b L H := by
  rw [GapBalance.mass_iff]
  constructor
  · intro tests b tip p hp M
    obtain ⟨m,H,l,test⟩ := tests b tip p hp M
    exact ⟨m,base p m,H,l,Nat.le_refl _,fun Z h w mix _ => test Z h w mix⟩
  intro tests b tip p hp M
  obtain ⟨m,L,H,l,_,test⟩ := tests b tip p hp M
  exact ⟨m,_,l,reduce tip test⟩
#print axioms screen
#print axioms compulsory
#print axioms reduce
#print axioms mass_iff
end FactorGrowth
