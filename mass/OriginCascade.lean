import OriginWindow
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Adjacent
namespace FiniteTransfer

/-- Keep the absolute deadline fixed when moving the meeting time forward. -/
theorem move {m n H u j : Nat} (le : m ≤ n) (lt : j<m)
    (a : Arrives m (n-m+H) u j) :
    Arrives n H (iter F (n-m) u) j ∧ iter F (n-m) u < 2^(n+43) := by
  obtain ⟨x,small,big,l,r,c,prev,dead,s,eq⟩ := a
  have meet : iter F (n+42-j) (x+2^j) = iter F (n-m) u := by
    rw [show n+42-j=m+42-j+(n-m) by omega,iter_F_add,eq]
  have nz : x+2^j ≠ 0 := by have := Nat.pow_pos (n := j) (by decide : 0 < 2); omega
  have size : (x+2^j).log2 = j := (Nat.log2_eq_iff nz).mpr
    ⟨by omega,(add_two_pow_mod_and_bits small).1⟩
  have top := (Rule30PeriodTwoWidth13.iter_top _ nz (n+42-j)).1
  rw [meet,size,show j+(n+42-j)+1=n+43 by omega] at top
  rw [show m+42-j+(n-m+H)=n+42-j+H by omega] at s
  exact ⟨⟨x,small,big,l,r,c,prev,dead,s,meet⟩,top⟩

/-- The four initial indices at m are all absent if the larger certificate
has enough room for the finite transfer. -/
theorem cascade {m n H : Nat} (room : m+3780 ≤ n)
    (long : n ≤ H) (clear : Clear n H) :
    ∀ u j, j<m → Arrives m (n-m+H) u j → start m+3 < j := by
  intro u j lt a
  obtain ⟨arr,sz⟩ := move (by omega : m ≤ n) lt a
  have h := no_early long clear sz (by omega) arr
  unfold start at *
  omega

theorem first_four {m n H : Nat} (large : 56 ≤ m) (room : m+3780 ≤ n)
    (long : n ≤ H) (clear : Clear n H) :
    ∀ u j, j<m → Arrives m (n-m+H) u j →
      ∀ p, p<2 → ∃ k, Gap m (n-m+H) u p k ∧ k ≤ start m+3 := by
  intro u j lt a p hp
  obtain ⟨k,pr,b⟩ := near large (by omega) lt a hp
  exact ⟨k,⟨pr,fun r => (Nat.not_lt.mpr b) (cascade room long clear u k pr.2.1 r)⟩,b⟩

/-- A single finite certificate rules out every endpoint below a second threshold. -/
theorem empty {m n H : Nat} (room : m+1886 ≤ start n) (long : n ≤ H)
    (clear : Clear n H) (u j : Nat) (lt : j<m) : ¬ Arrives m (n-m+H) u j := by
  intro a
  obtain ⟨arr,sz⟩ := move (by unfold start at room; omega : m ≤ n) lt a
  have h := no_early long clear sz (by unfold start at room; omega) arr
  omega

/-- Equivalence with a finite strip at the left edge of the prediction range.
Only the parity of an actual arrival needs to be considered. -/
theorem strip_iff : MassDiverges ↔
    ∀ N, ∃ n H, N ≤ n ∧ n ≤ H ∧
      ∀ u, u < 2^(n+43) → ∀ j, j<n → Arrives n H u j →
        ∃ k, Gap n H u (j%2) k ∧ k ≤ start n+1889 := by
  rw [← missing_iff_mass]
  constructor
  · intro good N
    obtain ⟨n,H,le,long,all⟩ := good (N+56)
    refine ⟨n,H,by omega,long,?_⟩
    intro u sz j lt a
    exact (localize (by omega) long lt a (by omega : j%2<2)).mp
      (all u sz ⟨j,lt,a⟩ _ (by omega))
  · intro strip N
    obtain ⟨n,H,le,long,all⟩ := strip (N+56)
    refine ⟨n,H,by omega,long,?_⟩
    rintro u sz ⟨j,lt,a⟩ p hp
    by_cases eq : j%2=p
    · subst p
      obtain ⟨k,g,_⟩ := all u sz j lt a
      exact ⟨k,g⟩
    · obtain ⟨k,g,_⟩ := other_parity (by omega) long lt a hp eq
      exact ⟨k,g⟩
#print axioms move
#print axioms cascade
#print axioms first_four
#print axioms empty
#print axioms strip_iff
end FiniteTransfer
