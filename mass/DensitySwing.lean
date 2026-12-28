import GapComplexity
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier MixedClock GapBalance

namespace FactorGrowth
set_option maxHeartbeats 4000000

def Swing (f : Nat → Nat) (s : Nat) := ∃ j,
  61*s<j ∧ 2*j≤1901*s ∧ count f j j+61*s<count f 0 j ∧
  32*count f 0 (2*j)+2*j<64*count f 0 j

def Variety (f : Nat → Nat) (s : Nat) :=
  Rich f (1301*s) (600*s) (630*s+1)

theorem counts_le {f : Nat → Nat} (bits : ∀ i, f i≤1) (i n : Nat) :
    count f i n≤n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ k ih => rw [count];have := bits (i+k);omega

theorem swing {s y t : Nat} (nz : y≠0) (z : readBit y t=false)
    (base : 4≤s) (size : y.log2+t≤2*s) (live : SurvivesTo y (t+19010*s+1)) :
    Variety (tens y t) s ∨ Swing (tens y t) s := by
  obtain many|⟨j,_,l,d⟩ := alternative (N:=600*s) (R:=1301*s) (B:=1901*s)
    (K:=41*s) (D:=30*s) (C:=61*s) nz z (survivesTo_mono (by omega) live)
    (by omega) (by omega) (by omega) (by omega)
  · left;unfold Variety
    rwa [show 630*s=600*s+30*s by omega]
  have u := counts_le (bits y t) 0 j
  have e := GapBalance.add (tens y t) 0 j j
  rw [Nat.zero_add,← Nat.two_mul] at e
  exact .inr ⟨j,by omega,l,d,by omega⟩

/-- An integer test for a fall of at most 1/32 in the frequency of tens
when the number of gaps doubles. A rise of any size is allowed. -/
def Stable (f : Nat → Nat) (M : Nat) :=
  ∀ j, M≤j → 64*count f 0 j≤32*count f 0 (2*j)+2*j

theorem deadline {s y t M : Nat} (nz : y≠0) (z : readBit y t=false)
    (base : 4≤s) (size : y.log2+t≤2*s) (le : M≤61*s+1)
    (stable : Stable (tens y t) M) (few : ¬Variety (tens y t) s) :
    ¬SurvivesTo y (t+19010*s+1) := by
  intro live
  obtain ⟨j,l,_,_,d⟩ := (swing nz z base size live).resolve_left few
  exact Nat.not_lt_of_ge (stable j (by omega)) d

/-- Explicit quantifiers for a tail of low complexity with recurring density drops. -/
theorem recurrent {y t : Nat} (nz : y≠0) (z : readBit y t=false)
    (live : ∀ H, SurvivesTo y H) (low : ∀ L, ∃ s, L≤s ∧ ¬Variety (tens y t) s) :
    ∀ M, ∃ j, M≤j ∧ 32*count (tens y t) 0 (2*j)+2*j<64*count (tens y t) 0 j := by
  intro M
  obtain ⟨s,h,few⟩ := low (M+y.log2+t+4)
  obtain ⟨j,l,_,_,d⟩ := (swing nz z (by omega) (by omega) (live _)).resolve_left few
  exact ⟨j,by omega,d⟩
#print axioms swing
#print axioms deadline
#print axioms recurrent
end FactorGrowth
