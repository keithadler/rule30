import HeaderTrigger
import HeaderPair
import HeaderCycles
import EdgeWitness
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Endpoint Repeat84 MixedClock
namespace CountLift.Header.Barrier
open Spatial
theorem verified : AllCycles := fun l m => Cert.covered l m

theorem sharp (M : Nat) : ∃ X q, M≤q ∧ 84≤q ∧ X >>> q∈MarkerBand.band ∧
    (∀ i, i<q → readBit X i=clock i) ∧ SurvivesTo X (q+19) ∧ ¬SurvivesTo X (q+20) := by
  obtain ⟨X,q,l,h,b,p,s⟩ := Edge.witness M
  exact ⟨X,q,l,h,b,p,s,deadline verified h b p⟩

theorem stopAtHeader {X q : Nat} (big : 84≤q) (head : X >>> q∈MarkerBand.band)
    (hit : q≤departure X) : ¬passes X ∨ ¬passes (jump X) := by
  by_cases a : passes X
  · exact .inr (fun p => Nat.not_lt_of_ge hit (shortPair verified big head a p))
  exact .inl a

theorem necessary {Y : Nat} (live : Immortal Y) (n : Nat) (late : 2494≤n) :
    departure (Spatial.orbit Y n)+5500≤Y.log2+age Y n := by
  have z := startZero (by decide) (live 1)
  exact mature verified (Adjacent.nonzero live) late (fun i _ => (forever z).mp live i)

theorem inside_iff :
    MassDiverges ↔ ∀ b∈tips, ∀ c, Fits b c → ∀ p, p<16 → ∀ M,
    ∃ m n, M≤m ∧ ∀ Y : Nat, Y >>> (Deep.index p m+50)=iterR 50 c →
      Y%2^102=Deep.code → inside Y (Deep.index p m) n=none :=
  terminate_iff verified
#print axioms verified
#print axioms sharp
#print axioms stopAtHeader
#print axioms necessary
#print axioms inside_iff
end CountLift.Header.Barrier
