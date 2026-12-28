import Returns
import Parity
import Adjacent
open Ruliology.CellularAutomata
open Rule30ZeroCoastBridge Rule30ZeroBoundary.IntegerForm Adjacent ForcedGrowth
namespace MassFrontier

/-- The parent has exact width k, begins with 10, and ends in 0x8156.
The proposed repair adds the adjacent bit, giving leading bits 110. -/
def SwitchParent (x k D : Nat) : Prop :=
  16 ≤ k ∧ x < 2^k ∧ x.testBit (k-1) = true ∧ x.testBit (k-2) = false ∧
  x % 65536 = 33110 ∧ k ≤ D ∧ SurvivesTo x D ∧ ¬ SurvivesTo x (D+1) ∧
  Eligible x D k

theorem late_repair (ex : ∃ y, Immortal y) (N : Nat) :
    ∃ x k D, N ≤ k ∧ SwitchParent x k D ∧ Immortal (x+2^k) := by
  obtain ⟨y,pref⟩ := choose_orbit ex
  obtain ⟨t,le,_,code⟩ := late_switch (initial_free pref.1) (N+16)
  rw [← iter_F_add] at code
  have reset : (iter F (6+t) y).testBit 0 = false := by
    have e := congrArg (fun u : Nat => u.testBit 0) code
    change ((iter F (6+t) y) % 2^16).testBit 0 = false at e
    rwa [Nat.testBit_mod_two_pow,decide_eq_true (by decide : 0 < 16),Bool.true_and] at e
  have even : (6+t)%2 = 0 := by
    by_cases a : (6+t)%2 = 0
    · exact a
    have bad := odd_read (h := 6+t) (by omega) (pref.1 _)
    unfold readBit at bad
    rw [reset] at bad
    contradiction
  let r := (6+t)/2
  have eq : 6+t = 2*r := by unfold r; omega
  rw [eq] at code reset
  obtain ⟨x,_,lt,b,c,s,⟨H,dead⟩,perm,row⟩ := at_reset_row pref (by omega : 1 ≤ r) reset
  let k := y.log2+2*r
  have big : 16 ≤ k := by unfold k; omega
  have low : x % 65536 = 33110 := by
    rw [row] at code
    change (x+2^k) % 2^16 = 33110 at code
    rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 big),
      (add_two_pow_mod_and_bits lt).2.1] at code
    exact code
  obtain ⟨D,_,ok,fail⟩ := first_failure (by rfl) dead
  have hi : k ≤ D := Nat.le_of_not_gt (fun h => fail (survivesTo_mono h s))
  exact ⟨x,k,D,by unfold k; omega,⟨big,lt,b,c,low,hi,ok,fail,
    (eligible_iff (by omega) lt hi ok fail).mpr ⟨perm _,Or.inr (perm _)⟩⟩,perm⟩

def AdjacentEscape : Prop :=
  ∃ N, ∀ x k D, N ≤ k → SwitchParent x k D → ∃ H, ¬ SurvivesTo (x+2^k) H

theorem adjacent_iff_mass : AdjacentEscape ↔ MassDiverges := by
  rw [← finite_seeds_terminate_iff_mass_diverges]
  constructor
  · rintro ⟨N,clear⟩ y
    apply Classical.byContradiction
    intro no
    have perm : Immortal y := fun h => Classical.byContradiction (fun bad => no ⟨h,bad⟩)
    obtain ⟨x,k,D,le,par,forever⟩ := late_repair ⟨y,perm⟩ N
    obtain ⟨H,bad⟩ := clear _ _ _ le par
    exact bad (forever H)
  · exact fun term => ⟨0,fun x k _ _ _ => term (x+2^k)⟩

theorem adjacent_iff_signals : AdjacentEscape ↔ ∀ n, ∃ h, n ≤ h ∧ Signal h :=
  adjacent_iff_mass.trans signals_iff_mass.symm
#print axioms late_repair
#print axioms adjacent_iff_signals

set_option maxRecDepth 20000 in
theorem delay123 :
    let x := 7393531858529471733676600033200275798
    SwitchParent x 123 123 ∧ SurvivesTo (x+2^123) 137 ∧ ¬ SurvivesTo (x+2^123) 138 := by
  dsimp only
  unfold SwitchParent Eligible
  decide +kernel
#print axioms delay123
end MassFrontier
