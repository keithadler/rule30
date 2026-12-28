import FramePhase
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Adjacent MassFrontier FiniteTransfer
namespace Frame80

def OddDeficits := ∀ N, ∃ n H, N<n ∧ n≤H ∧ ∀ j u, Entry n H j u → j%2=1 →
    2*loadAt n H u + N ≤ n

def EvenThird := ∀ N, ∃ n H, N<n ∧ n≤H ∧ ∀ j u, Entry n H j u → j%2=0 →
    ∃ y, Source n H j u y ∧ 3*SampleCap.count n H u y ≤ n

private theorem empty {p : Nat} (ex : Excludes p) (N : Nat) :
    ∃ n H, N<n ∧ n≤H ∧ ∀ j u, Entry n H j u → j%2=p → False := by
  obtain ⟨T,stab⟩ := stabilize (2^(N+1))
  refine ⟨N+1,N+1+T,by omega,by omega,?_⟩
  intro j u a par
  obtain ⟨y,nz,size,s,_⟩ := source_exists a.2.2
  have lt := a.1
  exact ex y (by omega) (stab y ((Nat.log2_lt nz).mp (by omega))
    (survivesTo_mono (by omega) s))

private theorem persistent {y : Nat} (s : Immortal y) :
    ∃ k, k%2=y.log2%2 ∧ ∀ n H, k<n → ∃ v, Entry n H k v := by
  obtain ⟨k,par,x,p,life⟩ : ∃ k, k%2=y.log2%2 ∧ ForcedAt k := by
    rcases forced_pair s (y.log2+1922) (by omega) (by omega) with a|a
    · exact ⟨y.log2+1922,by omega,a⟩
    · exact ⟨y.log2+1922+2,by omega,a⟩
  refine ⟨k,par,?_⟩
  intro n H lt
  have nz := nonzero life
  have size : (x+2^k).log2 = k :=
    (Nat.log2_eq_iff nz).mpr ⟨by omega,(add_two_pow_mod_and_bits p.2.1).1⟩
  have top := (Rule30PeriodTwoWidth13.iter_top _ nz (n+42-k)).1
  rw [size,show k+(n+42-k)=n+42 by omega] at top
  obtain ⟨big,small,a,c,low,_,prev,dead,_⟩ := p
  exact ⟨_,lt,top,x,small,big,a,c,low,prev,dead,life _,rfl⟩

theorem odd_iff : OddDeficits ↔ PhaseTest 1 := by
  rw [phase_iff]
  constructor
  · intro deficits y odd s
    obtain ⟨k,par,h⟩ := persistent s
    obtain ⟨n,H,lt,long,test⟩ := deficits (k+1889)
    obtain ⟨v,e⟩ := h n H (by omega)
    have cap := test k v e (by omega)
    have := odd_saturation long e.2.2 (by omega)
    omega
  · intro ex N
    obtain ⟨n,H,lt,long,no⟩ := empty ex N
    exact ⟨n,H,lt,long,fun j u a p => False.elim (no j u a p)⟩

theorem even_iff : EvenThird ↔ PhaseTest 0 := by
  rw [phase_iff]
  constructor
  · intro tests y even s
    obtain ⟨k,par,h⟩ := persistent s
    obtain ⟨n,H,lt,long,test⟩ := tests (2^(k+1927)*(k+1939)+k)
    obtain ⟨v,e⟩ := h n H (by omega)
    obtain ⟨z,src,cap⟩ := test k v e (by omega)
    have := SampleCap.lower long src (k+1927) (by omega)
    omega
  · intro ex N
    obtain ⟨n,H,lt,long,no⟩ := empty ex N
    exact ⟨n,H,lt,long,fun j u a p => False.elim (no j u a p)⟩

theorem split_counts : EvenThird ∧ OddDeficits ↔ MassDiverges := by
  rw [even_iff,odd_iff,mass_iff]
#print axioms odd_iff
#print axioms even_iff
#print axioms split_counts
end Frame80
