import DeepRate
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Adjacent
namespace DiagonalLedger

def deficit (Y a n : Nat) : Prop := ∀ i, n≤i → i≤n+2 →
  5*net Y a i (width Y a n)+3*(Y.log2+a : Nat)+25<2*(n : Int)

theorem rejects {Y a n : Nat} (nz : Y≠0) (lo : Y.log2+1<a) (l : 12≤a)
    (h : deficit Y a n) : ¬SurvivesTo Y (a+n+3) := by
  intro live
  obtain ⟨i,p,q,e⟩ := deep (n:=n) nz lo l live
  exact (Int.not_lt_of_ge e) (h i p q)

theorem fromDeficit (test : ∀ Y : Nat, Y≠0 → readBit Y 0=false →
    ∃ a n : Nat, Y.log2+1<a ∧ 12≤a ∧ deficit Y a n) :
    MassDiverges := by
  apply finite_seeds_terminate_iff_mass_diverges.mp
  intro Y
  apply Classical.byContradiction
  intro no
  have live : Immortal Y := fun H => Classical.byContradiction (fun e => no ⟨H,e⟩)
  obtain ⟨d,_,z,_⟩ := survivesTo_exists_reset_in_five_even_steps Y 0 1 (by decide) (live _)
  rw [Nat.zero_add] at z
  have g : Immortal (iter F (2*d) Y) := fun H => (survivesTo_shift_at_even_zero Y _ H (live _) z).1
  obtain ⟨a,n,lo,l,h⟩ := test _ (nonzero g) z
  exact rejects (nonzero g) lo l h (g _)
#print axioms rejects
#print axioms fromDeficit
end DiagonalLedger
