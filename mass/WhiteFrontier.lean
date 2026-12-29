import WhiteRare
import WhiteDynamics
import PartnerWindow
import InteriorOrbit
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Adjacent CountLift.Header CountLift.Header.Spatial
namespace DiagonalLedger

def Screen (X n : Nat) : Prop :=
  X%65536=33110 ∧ 2^20≤X%2^47 ∧ 2^32≤X%2^59 ∧ 2^36≤X%2^64 ∧
  ∀ t, t<n → readBit (X >>> 8) (t+4)=false →
    xor (readBit (X >>> 8) t) (readBit (X >>> 8) (t+8))=true

theorem necessaryScreen {X : Nat} (low : X%65536=33110)
    (a : 2^20≤X%2^47) (live : Immortal X) (n : Nat) : Screen X n := by
  refine ⟨low,a,bitBand low live,?_,fun t _ => paired live t⟩
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨j,pos,_,p⟩ := gap36 low small
  exact whiteRejects pos p (live _)

def Reject (n H : Nat) :=
  ∀ X ∈ remaining n, Screen X n →
    ∃ i, i<H ∧ ¬Interior.valid (orbit X i)

theorem uniform (md : MassDiverges) (n : Nat) (xs : List Nat) :
    ∃ H, ∀ X ∈ xs, Screen X n → ∃ i, i<H ∧ ¬Interior.valid (orbit X i) := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨H,h⟩ := ih
    by_cases s : Screen x n
    · have z : readBit x 0=false := by
        have l := s.1
        change x.testBit 0=false
        rw [Nat.testBit_zero];simp;omega
      obtain ⟨i,bad⟩ := orbit_mass_iff.mp md x z
      refine ⟨H+i+1,?_⟩
      intro Y m ok
      rcases List.mem_cons.mp m with rfl|p
      · exact ⟨i,by omega,fun v => bad ((Interior.exactTest _).mp v)⟩
      obtain ⟨j,l,b⟩ := h Y p ok
      exact ⟨j,by omega,b⟩
    refine ⟨H,?_⟩
    intro Y m ok
    rcases List.mem_cons.mp m with rfl|p
    · exact False.elim (s ok)
    exact h Y p ok

theorem frontier_iff : MassDiverges ↔ ∀ N, ∃ n H, N≤n ∧ Reject n H := by
  constructor
  · intro md N
    obtain ⟨H,h⟩ := uniform md N (remaining N)
    exact ⟨N,H,by omega,h⟩
  intro test
  apply orbit_mass_iff.mpr
  intro Y z
  apply Classical.byContradiction
  intro no
  have g := (forever z).mpr (fun i => Classical.byContradiction (fun h => no ⟨i,h⟩))
  obtain ⟨X,low,a,live⟩ := tenReset z g
  obtain ⟨n,H,l,reject⟩ := test (X.log2+1)
  have size : X<2^(16+n) := Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨i,_,bad⟩ := reject X (stable low live n size) (necessaryScreen low a live n)
  have reset : readBit X 0=false := by
    change X.testBit 0=false
    rw [Nat.testBit_zero];simp;omega
  exact bad ((Interior.exactTest _).mpr ((forever reset).mp live i))

#print axioms frontier_iff
end DiagonalLedger
