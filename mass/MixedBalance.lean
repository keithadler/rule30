import GapPalindrome
import MarkerFloor
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier Endpoint Continuation MixedClock
namespace GapBalance
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 8192

def scale (y t : Nat) := (y.log2+t+21)/6
def horizon (y t : Nat) := t+420*scale y t+1
def Required (y t : Nat) := Pair (tens y t) (42*scale y t)

theorem forced {y t : Nat} (z : readBit y t=false) (live : SurvivesTo y (horizon y t)) :
    Required y t := by
  have nz : y≠0 := by
    intro e
    have small := survivesTo_mono (by unfold horizon scale;omega : 2≤horizon y t) live
    rw [e] at small
    exact (by decide +kernel : ¬SurvivesTo 0 2) small
  exact witness (bits y t) (finite nz z (by unfold scale;omega) live)

theorem late {y : Nat} (live : ∀ H, SurvivesTo y H) (s : Nat) :
    ∃ t, s≤t ∧ t≤s+9 ∧ readBit y t=false ∧ Required y t := by
  obtain ⟨t,l,h,z⟩ := nearby s (live _)
  exact ⟨t,l,h,z,forced z (live _)⟩

/-- Choose a window beginning at the end of the compulsory ten.
Every later reset through T must also pass the same test. -/
def Mixed (Y S T : Nat) :=
  ∃ j, j+6<S ∧ readBit Y j=false ∧ gap Y j=10 ∧
    (∀ i, i<j+6 → readBit Y i=Repeat84.clock i) ∧
    readBit Y (j+10)=false ∧ Required Y (j+10) ∧
    ∀ t, j+10≤t → t≤T → readBit Y t=false → Required Y t

theorem after_ten {Y S T : Nat} (ten : FirstTen.NextTen Y S)
    (live : SurvivesTo Y (horizon Y (S+4+T))) : Mixed Y S T := by
  obtain ⟨j,l,z,g,past⟩ := ten
  have endz := reset (survivesTo_mono (by unfold horizon scale;omega) live) z
  rw [g] at endz
  have test (t : Nat) (h : t≤S+4+T) (a : readBit Y t=false) : Required Y t :=
    forced a (survivesTo_mono (by unfold horizon scale;omega) live)
  exact ⟨j,l,z,g,past,endz,test _ (by omega) endz,fun t _ hi a => test _ (by omega) a⟩

open MarkerLift

def Exclude (p m b H : Nat) := ∀ Z, Z >>> MarkerLift.width p m=Continuation.marker b →
    trace Z 26=fixedWord → Mixed (iter F 26 Z) (run (m+1)) H →
    ¬SurvivesTo (iter F 26 Z) H

def deadline (p m H : Nat) :=
  let L := MarkerLift.width p m+4886
  let t := run (m+1)+4+H
  t+420*((L+t+21)/6)+1

theorem reduce {p m b H : Nat} (tip : b∈tips) (test : Exclude p m b H) :
    Reject p m b (deadline p m H) := by
  intro Z head fixed ten live
  let Y := iter F 26 Z
  have nz : Y≠0 := by
    intro e
    have small : SurvivesTo Y 2 := survivesTo_mono (by unfold deadline;dsimp;omega) live
    rw [e] at small
    exact (by decide +kernel : ¬SurvivesTo 0 2) small
  have band : Y >>> (MarkerLift.width p m+26)∈FifthBand.band := by
    unfold Y
    rw [iter_F_shiftRight,head]
    have cert : FifthBand.band.all (fun u => decide (iterR 26 u∈FifthBand.band))=true :=
      by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp cert _ (heads tip).2.2.2.1)
  have top := List.all_eq_true.mp cert19 _ band
  rw [Bool.and_eq_true,decide_eq_true_eq] at top
  have small := top.1
  rw [Nat.shiftRight_eq_div_pow] at small
  have sz := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mp small
  rw [← Nat.pow_add,← Nat.log2_lt nz] at sz
  apply test Z head fixed (after_ten ten _)
  · exact survivesTo_mono (by unfold deadline;dsimp;omega) live
  exact survivesTo_mono (by change horizon Y _ ≤ _;unfold deadline horizon scale;dsimp;omega) live

theorem mass_iff : MassDiverges ↔ ∀ b∈tips, ∀ p, p<16 → ∀ M,
    ∃ m H, M≤m ∧ Exclude p m b H := by
  rw [MarkerLift.mass_iff]
  constructor
  · intro tests b tip p hp M
    obtain ⟨m,H,l,test⟩ := tests b tip p hp M
    refine ⟨m,H,l,?_⟩
    rintro Z head fixed ⟨j,l,z,g,past,_⟩
    exact test Z head fixed ⟨j,l,z,g,past⟩
  intro tests b tip p hp M
  obtain ⟨m,H,l,test⟩ := tests b tip p hp M
  exact ⟨m,_,l,reduce tip test⟩
#print axioms forced
#print axioms late
#print axioms after_ten
#print axioms reduce
#print axioms mass_iff
end GapBalance
