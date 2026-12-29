import PartnerLift
import PartnerBlocks
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Adjacent
namespace DiagonalLedger

theorem narrow (test : ∀ Z : Nat, Z%256=129 → 2^12≤Z%2^39 → 2^24≤Z%2^51 →
      (∀ r, readBit Z (2*r+1)=true) → ¬Partner Z) : MassDiverges :=
  strongTarget (fun _ small low => cover small low) test

theorem bitBand {X : Nat} (low : X%65536=33110) (live : Immortal X) :
    2^32≤X%2^59 := by
  apply Nat.le_of_not_gt
  intro small
  have r : (X >>> 8)%2^51%256=129 := by rw [Nat.shiftRight_eq_div_pow];omega
  have h : (X >>> 8)%2^51<2^24 := by rw [Nat.shiftRight_eq_div_pow];omega
  exact transfer (Z:=X >>> 8) (n:=43) (cover h r) (paired live)
#print axioms narrow
#print axioms bitBand
end DiagonalLedger
