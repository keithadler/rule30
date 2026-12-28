import PhaseDeep
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Adjacent MassFrontier HeadBand FiniteTransfer
namespace Frame80

theorem fills {k D y : Nat} (nz : y≠0) (par : y.log2%2=k%2)
    (big : y.log2+5073≤k) (s : SurvivesTo y (k+max 99 D-y.log2)) : Fits k D := by
  have mem := History.g1200.2 y nz (k+90-y.log2) (k+90-1199) (by omega) (by omega)
  obtain ⟨u,_,_,_,h,low,live,_⟩ := retreat (by omega : 1209≤k) (by omega) par
    (by decide +kernel : code∈Odd80.codes) mem s
  obtain ⟨un,size⟩ := size_of_head (by omega : 99≤k) h
  exact ⟨u,(Nat.log2_lt un).mp (by omega),un,size,low,h,live⟩

def flags (p D k : Nat) := decide (k%2=p ∧ Fits k D)
def total (p n D : Nat) := occupied (flags p D) n

/-- A deficit from half, even in the even case, forces every source
of the tested parity to have large starting index. -/
theorem pressure {p n D y : Nat} (nz : y≠0) (par : y.log2%2=p)
    (s : SurvivesTo y (n+max 99 D-y.log2)) :
    n ≤ 2*total p n D + y.log2 + 5074 := by
  have aux (m : Nat) (le : m≤n) :
      m ≤ 2*occupied (flags p D) m + y.log2+5073+(m+p+1)%2 := by
    induction m with
    | zero => omega
    | succ m ih =>
      specialize ih (by omega)
      rw [occupied]
      by_cases hit : y.log2+5073≤m ∧ m%2=p
      · have f : flags p D m=true := decide_eq_true
          ⟨hit.2,fills nz (by omega) hit.1 (survivesTo_mono (by omega) s)⟩
        rw [f,Bool.toNat_true]
        omega
      · omega
  have := aux n (Nat.le_refl _)
  unfold total
  omega

theorem even_from_deficit {m n D H u : Nat} (long : n≤H) (lo : 52≤n)
    (time : m+max 99 D≤n+42+H)
    (saving : 60*total 0 m D + 7*n + 267 + 30*5074 ≤ 30*m)
    (lane : Lane n H u 0) : 3*loadAt n H u ≤ n := by
  apply Nat.le_of_not_gt
  intro excess
  obtain ⟨j,early,a⟩ := early_excess lo long lane excess
  obtain ⟨i,lt,e,par⟩ := lane
  have p := meeting_parity (by omega) (by omega : j<n) lt a e
  obtain ⟨y,nz,size,s,_⟩ := source_exists a
  have := pressure (n := m) (D := D) (p := 0) nz (by omega) (survivesTo_mono (by omega) s)
  omega

theorem odd_from_deficit {m n D H u N : Nat} (long : 10≤H) (room : N<n)
    (time : m+max 99 D≤n+42+H)
    (saving : 2*oddCount m D + N+5075 ≤ m)
    (lane : Lane n H u 1) : 2*loadAt n H u + N ≤ n := by
  obtain ⟨i,lt,e,par⟩ := lane
  change 2*total 1 m D + N+5075 ≤ m at saving
  have clear (j : Nat) (small : j<N+1) : ¬Arrives n H u j := by
    intro a
    have p := meeting_parity long (by omega : j<n) lt a e
    obtain ⟨y,nz,size,s,_⟩ := source_exists a
    have := pressure (n := m) (D := D) (p := 1) nz (by omega) (survivesTo_mono (by omega) s)
    omega
  have := load_cap long room clear
  omega

def Savings (p : Nat) := ∀ N, ∃ m D, 2*total p m D + N ≤ m

theorem savings_iff (p : Nat) : Savings p ↔ Excludes p := by
  constructor
  · intro tests y par s
    obtain ⟨m,D,cap⟩ := tests (y.log2+5075)
    have := pressure (n := m) (D := D) (nonzero s) par (s _)
    omega
  · intro ex N
    obtain ⟨D,stab⟩ := stabilize (2^N)
    have aux (m : Nat) (le : m≤N) : occupied (flags p D) m=0 := by
      induction m with
      | zero => rfl
      | succ m ih =>
        have off : flags p D m=false := by
          apply decide_eq_false
          rintro ⟨par,z,small,_,size,_,_,s⟩
          exact ex z (by omega) (stab z (Nat.lt_of_lt_of_le small
            (Nat.pow_le_pow_right (by decide) le)) s)
        rw [occupied,off,ih (by omega)]; rfl
    exact ⟨N,D,by unfold total; rw [aux _ (by omega)]; omega⟩

theorem savings_mass : Savings 0 ∧ Savings 1 ↔ MassDiverges := by
  rw [savings_iff,savings_iff,← phase_iff,← phase_iff,mass_iff]
#print axioms pressure
#print axioms even_from_deficit
#print axioms odd_from_deficit
#print axioms savings_mass
end Frame80

namespace Frame80
/-- Covers give the same conclusions for the original counts, with
the deep-band certificate saving 100 widths in the transfer distance. -/
theorem early_clear {b T n H u j : Nat} (checks : Cover b T)
    (time : T≤n+42+H) (small : j+5073≤b) (par : j%2=b%2) :
    ¬Arrives n H u j := by
  intro a
  obtain ⟨y,nz,size,s,_⟩ := source_exists a
  have band := History.g1200.2 _ nz (b+90-j) (b+90-1199) (by omega) (by omega)
  exact settled checks (by omega) (by omega) par band (survivesTo_mono (by omega) s)

theorem cover_counts {b T n H u : Nat} (checks : Cover b T)
    (time : T≤n+42+H) (lo : 52≤n) (long : n≤H) (lane : Lane n H u (b%2)) :
    (b%2=0 → 7*n+267+30*5072 ≤ 30*b → 3*loadAt n H u ≤ n) ∧
    (∀ N, N<n → N+5073≤b → 2*loadAt n H u + N ≤ n) := by
  obtain ⟨i,lt,e,par⟩ := lane
  constructor
  · intro even scale
    apply Nat.le_of_not_gt
    intro ex
    obtain ⟨j,early,a⟩ := early_excess lo long (u := u) ⟨i,lt,e,by omega⟩ ex
    have p := meeting_parity (by omega) (by omega : j<n) lt a e
    exact early_clear checks time (by omega) (by omega) a
  · intro N room scale
    have clear (j : Nat) (small : j<N+1) : ¬Arrives n H u j := by
      intro a
      have p := meeting_parity (by omega) (by omega : j<n) lt a e
      exact early_clear checks time (by omega) (by omega) a
    have := load_cap (by omega : 10≤H) room clear
    omega
#print axioms cover_counts
end Frame80
