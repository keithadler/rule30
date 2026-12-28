import LongFloor
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint FiniteTransfer MixedClock
namespace CountLift.Basin
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def Missing (b H : Nat) : Prop := ∀ D, 32≤D → D≤40 → D%2=0 → ∀ Z,
  ∃ w∈words D, ∀ Y, FullReset b Y → iter F D Y=Z → trace Y D=w → ¬SurvivesTo Y H

theorem populated {D : Nat} (lo : 32≤D) (hi : D≤40) (e : D%2=0) :
    ∃ w, w∈words D := by
  have h : 0<tally D := by
    rw [counts D (by omega)]
    rcases (show D=32 ∨ D=34 ∨ D=36 ∨ D=38 ∨ D=40 by omega) with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  exact List.exists_mem_of_length_pos h

theorem missing_iff : MassDiverges ↔ ∀ p, p<2 → ∀ M,
    ∃ b H, M≤b ∧ b%2=p ∧ Missing b H := by
  constructor
  · intro md p hp M
    obtain ⟨b,H,l,same,_,test⟩ := single_iff.mp md p hp M
    refine ⟨b,H,l,same,?_⟩
    intro D lo hi e Z
    obtain ⟨w,m⟩ := populated lo hi e
    exact ⟨w,m,fun Y a _ _ s => Nat.lt_irrefl _ (test Y s _ a)⟩
  intro tests
  apply finite_seeds_terminate_iff_mass_diverges.mp
  intro y
  apply Classical.byContradiction
  intro bad
  have live : Immortal y := fun H => Classical.byContradiction (fun e => bad ⟨H,e⟩)
  obtain ⟨b,H,l,same,test⟩ := tests (y.log2%2) (by omega) (y.log2+28200)
  obtain ⟨D,Z,lo,hi,e,_,_,f⟩ := fan live l same
  obtain ⟨w,m,absent⟩ := test D lo hi e Z
  obtain ⟨Y,q,s,t,g⟩ := f 0 (by decide) w m
  exact absent Y q g t (s H)

theorem missing_floor {b H : Nat} (wide : 5599≤b) (test : Missing b H) : b<H+5455 := by
  apply Nat.lt_of_not_ge
  intro bad
  obtain ⟨Z,zero,batch⟩ := planted_groups (D:=40) wide (by decide) (by decide)
  obtain ⟨w,m,absent⟩ := test 40 (by decide) (by decide) (by decide) Z
  obtain ⟨xs,nd,len,p⟩ := batch
  have law : ∀ Y, (FullReset b Y ∧ SurvivesTo Y (b+2*40-5535) ∧ iter F 40 Y=Z) →
      SurvivesTo Y (40+11) ∧ iter F 40 Y=Z := fun _ a =>
        ⟨survivesTo_mono (by omega) a.2.1,a.2.2⟩
  obtain ⟨Y,⟨q,s,e⟩,t⟩ := (exact_iff law zero).mp ⟨xs,nd,len,p⟩ w m
  exact absent Y q e t (survivesTo_mono (by omega) s)
#print axioms missing_iff
#print axioms missing_floor
end CountLift.Basin
