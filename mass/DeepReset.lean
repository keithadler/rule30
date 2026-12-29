import DeepTarget
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint Repeat84 MixedClock
open CountLift.Header.Spatial
namespace DiagonalLedger

theorem tenReset {Y : Nat} (z : readBit Y 0=false) (live : Immortal Y) :
    ∃ X, X%65536=33110 ∧ 2^20≤X%2^47 ∧ Immortal X := by
  have ok : passes Y := (pass_iff z).mpr (live _)
  obtain ⟨lo,div,bits⟩ := ok
  rw [show departure Y+10=departure Y-6+16 by omega] at bits
  have tr := ((signature_iff _ _).mp bits).2
  let r := (departure Y-6)/2
  rw [show departure Y-6=2*r by unfold r;omega] at tr
  let X := iter F (2*r) Y
  have h := (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection 16 X 0 []).2.2
  change trace X 16=block10++block6 at tr
  rw [tr] at h
  have low : X%65536=33110 := h.symm
  have zero : X.testBit 0=false := by
    have b := congrArg (fun w : List Bool => w[0]?) tr
    rw [List.getElem?_eq_getElem (by rw [trace_length]; decide),trace_getElem _ _ _ (by decide)] at b
    exact Option.some.inj b
  have g : Immortal X := fun H =>
    (survivesTo_shift_at_even_zero Y r H (live _) zero).1
  refine ⟨X,low,?_,g⟩
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨i,_,bad⟩ := cut small (show readBit X 0=false from zero)
  exact bad ((forever (Y:=X) zero).mp g i)

theorem viaTen (test : ∀ X : Nat, X%65536=33110 → 2^20≤X%2^47 →
    ∃ t, 0<t ∧ white (iter F t X)=true) : MassDiverges := by
  apply orbit_mass_iff.mpr
  intro Y z
  apply Classical.byContradiction
  intro no
  have g := (forever z).mpr (fun i => Classical.byContradiction (fun h => no ⟨i,h⟩))
  obtain ⟨X,low,hi,live⟩ := tenReset z g
  obtain ⟨t,pos,pair⟩ := test X low hi
  exact whiteRejects pos pair (live _)

#print axioms tenReset
#print axioms viaTen
end DiagonalLedger
