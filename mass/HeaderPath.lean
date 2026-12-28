import HeaderChain
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint Repeat84 MixedClock
namespace CountLift.Header.Spatial
set_option maxHeartbeats 3000000

theorem sixBlocks {X d : Nat} (div : d%6=0)
    (pre : ∀ i, i<d → readBit X i=clock i) : Blocks (trace X d) := by
  induction d using Nat.strongRecOn generalizing X with
  | ind d ih =>
    by_cases h : d=0
    · subst d; exact .empty
    have first : trace X 6=block6 := by
      have eq : trace X 6=trace (rep wave 1 0) 6 := by
        apply List.ext_getElem
        · simp [trace_length]
        intro i hi _
        rw [trace_length] at hi
        rw [trace_getElem _ _ _ hi,trace_getElem _ _ _ hi]
        exact (pre i (by omega)).trans (wave_read 0 0 i (by omega)).symm
      exact eq.trans (by decide +kernel)
    rw [show d=6+(d-6) by omega,trace_add,first]
    apply Blocks.six
    apply ih (d-6) (by omega) (by omega)
    intro i l
    rw [reading,pre _ (by omega)]
    simp [clock]

theorem valid {Y t n v : Nat} (prefixOk : Blocks (trace Y t)) (h : Chain Y t n v) :
    Blocks (trace Y v) := by
  induction n generalizing v with
  | zero => change v=t at h; rwa [h]
  | succ n ih =>
    obtain ⟨a,u,p,⟨l,⟨z,_,_⟩,ten,pre⟩,rfl⟩ := h
    have m := pre (u-a) (by omega)
    rw [Nat.add_sub_of_le l,z] at m
    have div : (u-a)%6=0 := by
      apply Classical.byContradiction
      intro ne
      simp [clock,ne] at m
    have mid : Blocks (trace (iter F a Y) (u-a)) :=
      sixBlocks div (fun i hi => by rw [reading];exact pre _ (by omega))
    have earlier := CountLift.Header.concat (ih p) mid
    rw [← trace_add,Nat.add_sub_of_le l] at earlier
    rw [trace_add,ten]
    exact CountLift.Header.concat earlier (.ten .empty)

theorem accepted {Y t n v : Nat} (prefixOk : Blocks (trace Y t)) (h : Chain Y t n v)
    (pos : 0<n) : SurvivesTo Y (v+1) := by
  have e : readBit Y v=false := by
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨a,u,_,step,rfl⟩ := h
      exact step.2.1.2.2
  unfold SurvivesTo
  rw [trace_add,show trace (iter F v Y) 1=[false] from congrArg (fun b => [b]) e]
  exact (OddDescent.glue _ (valid prefixOk h) _ (by decide) (by decide)).1

theorem ninePrefix {Y : Nat} (low : Y%2^102=Deep.code) : Blocks (trace Y 96) := by
  have e := (Deep.code_iff Y).mp low
  rw [← trace_take _ 96 102 (by decide),e,← show Deep.nine.length=96 by rfl,List.take_left]
  exact Deep.legal

theorem paths_iff {Y r c : Nat} (mem : c∈MarkerBand.band) (top : Y >>> (r+50)=iterR 50 c)
    (low : Y%2^102=Deep.code) : Immortal Y ↔ ∀ n, ∃ v, Chain Y 96 n v := by
  constructor
  · intro live n
    obtain ⟨v,h,_⟩ := uniform (n:=n) mem top (Deep.observations low).2.1 (live _)
    exact ⟨v,h⟩
  intro all H
  obtain ⟨v,h⟩ := all (H+1)
  have := (count h).1
  exact survivesTo_mono (by omega) (accepted (ninePrefix low) h (by omega))

#print axioms paths_iff
end CountLift.Header.Spatial
