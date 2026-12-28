import MissingSuffix
import OuterBits
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint FiniteTransfer MixedClock
namespace CountLift.Basin
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def LowFailure (b H : Nat) := ∀ Y : Nat, FullReset b Y → Y%2^22=0x364116 → ¬SurvivesTo Y H

theorem low_forced {y b : Nat} (live : Immortal y) (late : y.log2+28200≤b)
    (same : b%2=y.log2%2) : ∃ Y : Nat, FullReset b Y ∧ Y%2^22=0x364116 ∧ Immortal Y := by
  obtain ⟨D,Z,lo,hi,e,_,_,f⟩ := fan live late same
  obtain ⟨w,g,l,t⟩ := fill_even (n:=D-16) (by omega) (by omega)
  have len : Header.start.length=16 := rfl
  have a := complete (Header.concat Header.legalStart g)
  rw [List.length_append,len,l,show 16+(D-16)=D by omega] at a
  obtain ⟨Y,q,s,tr,_⟩ := f 0 (by decide) _ a
  rw [Nat.sub_zero] at tr
  refine ⟨Y,q,(Header.bits Y).mp ?_,s⟩
  rw [← trace_take _ 22 D (by omega),tr,List.take_append,
    List.take_of_length_le (by omega : Header.start.length≤22),len,show 22-16=6 by decide,t]

theorem low_iff : MassDiverges ↔ ∀ p, p<2 → ∀ M,
    ∃ b H, M≤b ∧ b%2=p ∧ LowFailure b H := by
  constructor
  · intro md p hp M
    obtain ⟨b,H,l,same,_,test⟩ := single_iff.mp md p hp M
    exact ⟨b,H,l,same,fun Y a _ s => Nat.lt_irrefl _ (test Y s _ a)⟩
  intro tests
  apply finite_seeds_terminate_iff_mass_diverges.mp
  intro y
  apply Classical.byContradiction
  intro bad
  have live : Immortal y := fun H => Classical.byContradiction (fun e => bad ⟨H,e⟩)
  obtain ⟨b,H,l,same,test⟩ := tests (y.log2%2) (by omega) (y.log2+28200)
  obtain ⟨Y,q,t,s⟩ := low_forced live l same
  exact test Y q t (s H)

theorem low_floor {b H : Nat} (wide : 5085≤b) (test : LowFailure b H) : b<H+5035 := by
  have tip : ChainBand.band[6]!∈tips := List.mem_cons.mpr (.inl rfl)
  obtain ⟨c,fit,_⟩ := Header.fixed tip
  let r := b-5085
  have eq : r+5085=b := by unfold r;omega
  suffices r+50<max H 11 by omega
  apply Header.floor (c:=c) Header.legalStart rfl
  intro Y top tr s
  obtain ⟨h,head,l⟩ := Header.full tip fit top
  have a := attain head l (survivesTo_mono (by omega) s) 8 (by decide)
  rw [quota8,eq] at a
  exact test Y a ((Header.bits Y).mp tr) (survivesTo_mono (by omega) s)

#print axioms low_forced
#print axioms low_iff
#print axioms low_floor
end CountLift.Basin
