import PartnerFast
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Adjacent CountLift.Header.Spatial
namespace DiagonalLedger

theorem readMod (Z H t : Nat) (l : t<H) : readBit (Z%2^H) t=readBit Z t := by
  have e := congrArg (fun a : List Bool => a[t]?) (trace_mod_pow2 Z H)
  rw [List.getElem?_eq_getElem (by rw [trace_length];omega),
    List.getElem?_eq_getElem (by rw [trace_length];omega),
    trace_getElem _ _ _ l,trace_getElem _ _ _ l] at e
  exact Option.some.inj e

theorem transfer {Z n : Nat} (bad : miss (Z%2^(n+8)) n=true) : ¬Partner Z := by
  apply fastReject (n:=n)
  obtain ⟨t,l,a,b⟩ := (miss_iff _ _).mp bad
  rw [readMod _ _ _ (by omega)] at a
  rw [readMod _ _ _ (by omega),readMod _ _ _ (by omega)] at b
  exact (miss_iff _ _).mpr ⟨t,l,a,b⟩

theorem oddProjected {X : Nat} (live : Immortal X) (r : Nat) :
    readBit (X >>> 8) (2*r+1)=true := by
  obtain ⟨G,h,tr⟩ := clockOfLive live
  rw [dropEight h tr,Rule30SpacingRenormalization.boundary_odd]

theorem strongTarget
    (cover : ∀ Z : Nat, Z<2^24 → Z%256=129 → miss Z 43=true)
    (test : ∀ Z : Nat, Z%256=129 → 2^12≤Z%2^39 → 2^24≤Z%2^51 →
      (∀ r, readBit Z (2*r+1)=true) → ¬Partner Z) : MassDiverges := by
  apply orbit_mass_iff.mpr
  intro Y z
  apply Classical.byContradiction
  intro no
  have g := (forever z).mpr (fun i => Classical.byContradiction (fun h => no ⟨i,h⟩))
  obtain ⟨X,low,hi,live⟩ := tenReset z g
  let Z := X >>> 8
  have res : Z%256=129 := by unfold Z;rw [Nat.shiftRight_eq_div_pow];omega
  have l : 2^12≤Z%2^39 := by unfold Z;rw [Nat.shiftRight_eq_div_pow];omega
  have wide : 2^24≤Z%2^51 := by
    apply Nat.le_of_not_gt
    intro small
    have r : Z%2^51%256=129 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 256∣2^51)]
      exact res
    exact transfer (Z:=Z) (n:=43) (cover _ small r) (paired live)
  exact test Z res l wide (oddProjected live) (paired live)
#print axioms transfer
#print axioms strongTarget
end DiagonalLedger
