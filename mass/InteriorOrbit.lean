import InteriorShadow
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier Repeat84 MixedClock Adjacent
namespace CountLift.Header.Interior
open Spatial Barrier

theorem shift (Y n i : Nat) : Spatial.orbit Y (n+i)=Spatial.orbit (Spatial.orbit Y n) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [← Nat.add_assoc,succOrbit,ih,succOrbit]

theorem growth (Y n : Nat) : 4*n≤age Y n := by
  induction n with
  | zero => omega
  | succ n ih => rw [age];omega

def valid (Z : Nat) :=
  let k := departure Z
  6≤k ∧ k%6=0 ∧ (Z >>> k)%1024=Tiles.expected (k%2688)

theorem exactTest (Z : Nat) : valid Z ↔ passes Z := by
  have h (k : Nat) : Tiles.expected (k%2688)=Tiles.expected k := by
    unfold Tiles.expected Tiles.word Tiles.phase
    rw [show (k%2688)%84=k%84 by omega,show (k%2688/84+31)%32=(k/84+31)%32 by omega]
  simp only [valid,h,Tiles.compact]

theorem earlier {Y n : Nat} (nz : Y≠0) (late : 41416+Y.log2≤4*n) :
    valid (replay Y (age Y n)) ↔ passes (Spatial.orbit Y n) := by
  rw [exactTest,evolve]
  exact (advance nz (Nat.le_trans late (growth _ _))).2

/-- The jumps here continue to be defined even after a failed test.
Eventual success would itself give a new immortal reset seed. -/
theorem late_iff : MassDiverges ↔ ∀ Y : Nat, Y≠0 → ∀ N, ∃ n, N≤n ∧
    41416+Y.log2≤4*n ∧ ¬valid (replay Y (age Y n)) := by
  constructor
  · intro md Y nz N
    let a := N+41416+Y.log2
    by_cases h : passes (Spatial.orbit Y a)
    · obtain ⟨i,bad⟩ := orbit_mass_iff.mp md _ (bridge h).2
      refine ⟨a+1+i,by omega,by omega,?_⟩
      rw [earlier nz (by omega),shift,succOrbit]
      exact bad
    refine ⟨a,by omega,by omega,?_⟩
    rwa [earlier nz (by omega)]
  intro h
  apply orbit_mass_iff.mpr
  intro Y z
  by_cases nz : Y=0
  · apply Classical.byContradiction
    intro no
    exact nonzero ((forever z).mpr (fun n => Classical.byContradiction
      (fun e => no ⟨n,e⟩))) nz
  obtain ⟨n,_,le,bad⟩ := h Y nz 0
  exact ⟨n,fun p => bad ((earlier nz le).mpr p)⟩

#print axioms framed
#print axioms earlier
#print axioms late_iff
end CountLift.Header.Interior
