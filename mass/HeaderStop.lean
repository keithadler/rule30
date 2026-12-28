import HeaderScan
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint Repeat84 MixedClock
namespace CountLift.Header.Spatial

theorem stop {Y c t r n : Nat} (mem : c∈MarkerBand.band)
    (top : Y >>> (r+50)=iterR 50 c) (z : readBit Y t=false)
    (h : walk Y r t n=none) : ¬SurvivesTo Y (endAt r t n+1) := by
  intro live
  obtain ⟨v,p,_⟩ := uniform (n:=n) mem top z live
  rw [(walk_iff mem top).mpr p] at h
  contradiction

theorem reach {Y c t r n v : Nat} (mem : c∈MarkerBand.band)
    (top : Y >>> (r+50)=iterR 50 c) (h : Chain Y t n v) : v≤endAt r t n := by
  induction n generalizing v with
  | zero => change v=t at h;rw [h,endAt]; exact Nat.le_refl _
  | succ n ih =>
    obtain ⟨a,u,p,s,rfl⟩ := h
    have le := ih p
    obtain ⟨i,l,ne⟩ := mismatch (band mem top a)
    have bound : u-a+6<r+61+a := by
      apply Nat.lt_of_not_ge
      intro bad
      exact ne ((reading _ _ _).trans (s.2.2.2 i (by omega)))
    rw [endAt]
    omega

theorem walk_mass_iff : MassDiverges ↔ ∀ b∈tips, ∀ c, Fits b c → ∀ p, p<16 → ∀ M,
    ∃ m n, M≤m ∧ ∀ Y : Nat, Y >>> (Deep.index p m+50)=iterR 50 c →
      Y%2^102=Deep.code → walk Y (Deep.index p m) 96 n=none := by
  rw [finite_chain_iff]
  constructor
  · intro tests b tip c fit p hp M
    obtain ⟨m,n,l,h⟩ := tests b tip c fit p hp M
    refine ⟨m,n,l,?_⟩
    intro Y top low
    cases e : walk Y (Deep.index p m) 96 n with
    | none => rfl
    | some v =>
      have a := (walk_iff fit.1 top).mp e
      exact False.elim (h Y top low v (reach fit.1 top a) a)
  intro tests b tip c fit p hp M
  obtain ⟨m,n,l,h⟩ := tests b tip c fit p hp M
  refine ⟨m,n,l,?_⟩
  intro Y top low v _ a
  have eq := (walk_iff fit.1 top).mpr a
  rw [h Y top low] at eq
  contradiction

#print axioms stop
#print axioms reach
#print axioms walk_mass_iff
end CountLift.Header.Spatial
