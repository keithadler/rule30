import Ruliology.CellularAutomata.Rule30MaskedPacking
import FactorBound

/-! Attribution check. The PrizeKit credits @jangsa and OpenAI Codex for
Rule30MaskedPacking, using Mateo Molina and collaborators' Rule30RepeatRecurrence.
The definitions below the imports match without any translation lemma.
See GROWTH.md for the difference between this result and the B35 application. -/
open Ruliology.CellularAutomata
namespace FactorGrowth

theorem kit_packing {f : Nat → Nat} {E : Nat} (lim : Limited f E) (N : Nat) :
    Rich f (2*N+E) N (N+N/5-E) :=
  Rule30MaskedPacking.packing (w:=f) (E:=E) lim N

theorem kit_trace {y : Nat} (nz : y≠0) (t N : Nat) :
    Rich (stream y t) (2*N+(y.log2+t)) N (N+N/5-(y.log2+t)) :=
  kit_packing (limited nz t) N

/-- Under the repeat bound obtained in the absence of the specified drop. -/
theorem kit_at_swing_scale {f : Nat → Nat} {s : Nat} (lim : Limited f (41*s)) :
    Rich f (1241*s) (600*s) (679*s) := by
  have h := kit_packing lim (600*s)
  rwa [show 2*(600*s)+41*s=1241*s by omega,
    show 600*s+600*s/5-41*s=679*s by omega] at h

#print axioms kit_packing
#print axioms kit_trace
#print axioms kit_at_swing_scale
end FactorGrowth
