import SaturatedFork
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint FiniteTransfer MixedClock
namespace CountLift.Basin
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem five {y b : Nat} (live : Immortal y) (late : y.log2+28200≤b)
    (same : b%2=y.log2%2) :
    ∃ D Z, 32≤D ∧ D≤40 ∧ Immortal Z ∧ 5≤tally D ∧
      Batch (fun Y => FullReset b Y ∧ Immortal Y ∧ iter F D Y=Z) (tally D) := by
  obtain ⟨D,Z,l,u,e,z,_,f⟩ := fan live late same
  refine ⟨D,Z,l,u,z,?_,?_⟩
  · rw [counts D (by omega)]
    rcases (show D=32 ∨ D=34 ∨ D=36 ∨ D=38 ∨ D=40 by omega) with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  apply collect (obs:=fun Y => trace Y D) (unique D)
  intro w m
  obtain ⟨Y,full,a,t,eq⟩ := f 0 (by decide) w m
  exact ⟨Y,⟨full,a,eq⟩,t⟩

def Rare (b H : Nat) := ∀ D, 32≤D → D≤40 → ∀ Z m,
  Batch (fun Y => FullReset b Y ∧ SurvivesTo Y H ∧ iter F D Y=Z) m → m<5

theorem single_iff : MassDiverges ↔ ∀ p, p<2 → ∀ M,
    ∃ b H, M≤b ∧ b%2=p ∧ 11≤H ∧ ExcludeReset b H := by
  constructor
  · intro md p hp M
    obtain ⟨k,H,late,t,h⟩ := reset_window_iff.mp md M
    let b := k+(if k%2=p then 0 else 1)
    have r : k≤b ∧ b≤k+1 ∧ b%2=p := by unfold b;split <;> omega
    exact ⟨b,H,by omega,r.2.2,t,h b (by omega) (by omega)⟩
  intro tests
  apply finite_seeds_terminate_iff_mass_diverges.mp
  intro y
  apply Classical.byContradiction
  intro bad
  have live : Immortal y := fun H => Classical.byContradiction (fun e => bad ⟨H,e⟩)
  obtain ⟨b,H,l,same,_,test⟩ := tests (y.log2%2) (by omega) (y.log2+28200)
  obtain ⟨D,Z,_,_,_,big,xs,_,len,p⟩ := five live l same
  obtain ⟨Y,h⟩ := List.exists_mem_of_length_pos (show 0<xs.length by omega)
  exact Nat.lt_irrefl _ (test Y ((p Y h).2.1 H) _ (p Y h).1)

theorem rare_iff : MassDiverges ↔ ∀ p, p<2 → ∀ M,
    ∃ b H, M≤b ∧ b%2=p ∧ Rare b H := by
  constructor
  · intro md p hp M
    obtain ⟨b,H,l,same,_,test⟩ := single_iff.mp md p hp M
    refine ⟨b,H,l,same,?_⟩
    rintro D _ _ Z m ⟨xs,_,len,a⟩
    apply Nat.lt_of_not_ge
    intro big
    obtain ⟨Y,h⟩ := List.exists_mem_of_length_pos (show 0<xs.length by omega)
    exact Nat.lt_irrefl _ (test Y (a Y h).2.1 _ (a Y h).1)
  intro tests
  apply finite_seeds_terminate_iff_mass_diverges.mp
  intro y
  apply Classical.byContradiction
  intro bad
  have live : Immortal y := fun H => Classical.byContradiction (fun e => bad ⟨H,e⟩)
  obtain ⟨b,H,l,same,test⟩ := tests (y.log2%2) (by omega) (y.log2+28200)
  obtain ⟨D,Z,lo,hi,_,big,xs,nd,len,a⟩ := five live l same
  exact Nat.not_lt_of_ge big (test D lo hi Z _ ⟨xs,nd,len,fun Y h =>
    ⟨(a Y h).1,(a Y h).2.1 H,(a Y h).2.2⟩⟩)

theorem fork_iff : MassDiverges ↔ ∀ p, p<2 → ∀ M,
    ∃ b H, M≤b ∧ b%2=p ∧ ∀ Z, Fork b Z → ¬SurvivesTo Z H := by
  constructor
  · intro md p hp M
    obtain ⟨b,H,l,same,_,test⟩ := single_iff.mp md p hp (M+16)
    refine ⟨b-16,H,by omega,by omega,?_⟩
    intro Z f s
    rw [← Nat.sub_add_cancel (show 16≤b by omega)] at test
    exact Nat.lt_irrefl _ (test Z s _ f.1)
  intro tests
  apply finite_seeds_terminate_iff_mass_diverges.mp
  intro y
  apply Classical.byContradiction
  intro bad
  have live : Immortal y := fun H => Classical.byContradiction (fun e => bad ⟨H,e⟩)
  obtain ⟨b,H,l,same,test⟩ := tests (y.log2%2) (by omega) (y.log2+28200)
  obtain ⟨Z,z,f⟩ := fork_forced live l same
  exact test Z f (z H)

#print axioms fan
#print axioms fork_forced
#print axioms five
#print axioms single_iff
#print axioms rare_iff
#print axioms fork_iff
end CountLift.Basin
