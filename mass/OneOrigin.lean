import OriginLeader
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier
namespace FiniteTransfer

def base (n p : Nat) := start n + (if start n % 2 = p then 0 else 1)
def probe (n u p : Nat) :=
  let b := base n p
  if readBit u (2*b-n-48) then b else b+2

theorem probe_spec {n H j u p : Nat} (large : 56 ≤ n) (long : n ≤ H)
    (e : Entry n H j u) (hp : p<2) :
    Predicted n u p (probe n u p) ∧ probe n u p ≤ start n+3 ∧
    ∀ k, Predicted n u p k → probe n u p ≤ k := by
  obtain ⟨k,⟨lo,hi,par,tick⟩,b⟩ := near large long e.1 e.2.2 hp
  have fit : n+48 ≤ 2*base n p ∧ base n p ≤ start n+1 ∧
      base n p % 2 = p ∧ start n ≤ base n p := by
    unfold base start; split <;> omega
  unfold probe
  dsimp only
  split
  · rename_i yes
    refine ⟨⟨fit.1,by unfold start at *; omega,fit.2.2.1,yes⟩,by omega,?_⟩
    rintro l ⟨a,_,c,_⟩
    unfold start at *
    omega
  · rename_i no
    have diff : k ≠ base n p := fun eq => no (eq ▸ tick)
    have eq : base n p + 2 = k := by unfold start at *; omega
    rw [eq]
    refine ⟨⟨lo,hi,par,tick⟩,b,?_⟩
    rintro l ⟨a,_,c,t⟩
    have d : l ≠ base n p := fun h => no (h ▸ t)
    unfold start at *
    omega

def Single (n H : Nat) := ∀ j u, First n H j u → ¬ Arrives n H u (probe n u (j%2))

theorem pass_of_single {n H : Nat} (large : 56 ≤ n) (long : n ≤ H)
    (one : Single n H) : Pass n H := by
  intro j u a
  obtain ⟨p,b,_⟩ := probe_spec large long a.1 (by omega : j%2 < 2)
  exact ⟨_,⟨p,one j u a⟩,by omega⟩

theorem shrink {m n H : Nat} (large : 56 ≤ m) (room : m+3780 ≤ n)
    (long : n ≤ H) (pass : Pass n H) : Single m (n-m+H) := by
  intro j u a hit
  obtain ⟨p,b,_⟩ := probe_spec large (by omega) a.1 (by omega : j%2<2)
  obtain ⟨arr,sz⟩ := move (by omega : m ≤ n) p.2.1 hit
  have bad := all_early_absent long pass (l := probe m u (j%2)) (v := iter F (n-m) u)
    ⟨Nat.lt_of_lt_of_le p.2.1 (by omega),sz,arr⟩
  unfold start at *
  omega

theorem single_iff : MassDiverges ↔ ∀ N, ∃ n H, N ≤ n ∧ n ≤ H ∧ Single n H := by
  rw [one_iff]
  constructor
  · intro cert N
    obtain ⟨n,H,b,l,p⟩ := cert (N+3836)
    exact ⟨N+56,n-(N+56)+H,by omega,by omega,shrink (by omega) (by omega) l p⟩
  · intro cert N
    obtain ⟨n,H,b,l,p⟩ := cert (N+56)
    exact ⟨n,H,by omega,l,pass_of_single (by omega) l p⟩
#print axioms probe_spec
#print axioms pass_of_single
#print axioms shrink
#print axioms single_iff
end FiniteTransfer
