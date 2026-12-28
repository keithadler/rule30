import OriginCascade
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier
namespace FiniteTransfer

def Entry (n H j u : Nat) := j<n ∧ u < 2^(n+43) ∧ Arrives n H u j
def First (n H j u : Nat) := Entry n H j u ∧
  (∀ l v, Entry n H l v → j ≤ l) ∧ (∀ v, Entry n H j v → u ≤ v)

private theorem leastNat (P : Nat → Prop) (ex : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  obtain ⟨n,hn⟩ := ex
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases lower : ∃ m, m < n ∧ P m
    · obtain ⟨m,lt,h⟩ := lower
      exact ih m lt h
    · exact ⟨n,hn,fun m h => Nat.le_of_not_lt (fun lt => lower ⟨m,lt,h⟩)⟩

theorem first_exists {n H : Nat} (ex : ∃ j u, Entry n H j u) :
    ∃ j u, First n H j u := by
  obtain ⟨j,ok,mn⟩ := leastNat (fun j => ∃ u, Entry n H j u) ex
  obtain ⟨u,a,b⟩ := leastNat (Entry n H j) ok
  exact ⟨j,u,a,fun l v h => mn l ⟨v,h⟩,b⟩

theorem unique {n H j u l v : Nat} (a : First n H j u) (b : First n H l v) :
    j=l ∧ u=v := by
  have e := Nat.le_antisymm (a.2.1 l v b.1) (b.2.1 j u a.1)
  subst l
  exact ⟨rfl,Nat.le_antisymm (a.2.2 v b.1) (b.2.2 u a.1)⟩

/-- Empty tables pass. Otherwise only the least origin, least endpoint and
its own parity enter the gap test. -/
def Pass (n H : Nat) := ∀ j u, First n H j u →
  ∃ k, Gap n H u (j%2) k ∧ k ≤ start n+1889

theorem all_early_absent {n H : Nat} (long : n ≤ H) (pass : Pass n H)
    {l v : Nat} (e : Entry n H l v) : start n < l+1887 := by
  obtain ⟨j,u,a⟩ := first_exists (n := n) (H := H) ⟨l,v,e⟩
  obtain ⟨k,⟨p,no⟩,_⟩ := pass j u a
  have le := a.2.1 l v e
  have lo := p.1
  apply Nat.lt_of_not_ge
  intro early
  exact no (transfer long a.1.2.2 (by unfold start at early; omega) p)

theorem global_cap {n H : Nat} (large : 56 ≤ n) (long : n ≤ H) (pass : Pass n H)
    (v : Nat) (sz : v < 2^(n+43)) : 4 * loadAt n H v ≤ n+3750 := by
  have cap := load_cap (n := n) (H := H) (u := v) (b := start n - 1886)
    (by omega) (by unfold start; omega) (by
      intro l h e
      have b := all_early_absent long pass (l := l) (v := v)
        ⟨by unfold start at h; omega,sz,e⟩
      omega)
  unfold start at cap
  omega

theorem from_one {m n H : Nat} (large : 56 ≤ m) (room : m+3780 ≤ n)
    (long : n ≤ H) (pass : Pass n H) : Clear m (n-m+H) := by
  rintro u _ ⟨j,lt,a⟩ p hp
  obtain ⟨k,pr,b⟩ := near large (by omega) lt a hp
  refine ⟨k,pr,?_⟩
  intro r
  obtain ⟨arr,sz⟩ := move (by omega : m ≤ n) pr.2.1 r
  have bad := all_early_absent long pass (l := k) (v := iter F (n-m) u)
    ⟨Nat.lt_of_lt_of_le pr.2.1 (by omega),sz,arr⟩
  unfold start at *
  omega

theorem one_iff : MassDiverges ↔ ∀ N, ∃ n H, N ≤ n ∧ n ≤ H ∧ Pass n H := by
  constructor
  · intro md N
    obtain ⟨n,H,b,l,all⟩ := strip_iff.mp md N
    exact ⟨n,H,b,l,fun j u f => all u f.1.2.1 j f.1.1 f.1.2.2⟩
  · intro cert
    apply missing_iff_mass.mp
    intro N
    obtain ⟨n,H,b,l,p⟩ := cert (N+3836)
    exact ⟨N+56,n-(N+56)+H,by omega,by omega,from_one (by omega) (by omega) l p⟩
#print axioms first_exists
#print axioms unique
#print axioms all_early_absent
#print axioms global_cap
#print axioms from_one
#print axioms one_iff
end FiniteTransfer
