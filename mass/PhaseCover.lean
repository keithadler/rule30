import PhaseTransfer
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins Adjacent MassFrontier HeadBand FiniteTransfer
namespace Frame80

/-- Eight checks per parity. Each may use its own width, suffix and deadline. -/
def Cover (b T : Nat) := ∀ d, d≤6 → d%2=0 → ∀ h ∈ reps,
    ∃ r v D, v ∈ Odd80.codes ∧ b+d+8*r+max 99 D ≤ T ∧ ClearAt (b+d+8*r) h v D

theorem eliminate {b T y : Nat} (checks : Cover b T)
    (nz : y≠0) (small : y.log2+5173≤b) (par : y.log2%2=b%2) :
    ¬ SurvivesTo y (T-y.log2) := by
  intro s
  obtain ⟨d,le,even,mem⟩ := align nz (by omega : y.log2+324≤b)
  obtain ⟨r,v,D,hv,lim,ban⟩ := checks d le even _ mem
  obtain ⟨u,un,size,head,low,live⟩ := transport nz (k := b+d+8*r) (D := D)
    (by omega) (by omega) hv (survivesTo_mono (by omega) s)
  rw [same nz (by omega : y.log2+324≤b+d) r] at head
  exact ban u un size head low live

theorem no_entry {b T n H u j : Nat} (checks : Cover b T)
    (time : T ≤ n+42+H) (small : j+5173≤b) (par : j%2=b%2) :
    ¬ Arrives n H u j := by
  intro a
  obtain ⟨y,nz,size,s,_⟩ := source_exists a
  exact eliminate checks nz (by omega) (by omega) (survivesTo_mono (by omega) s)

theorem full_even {b T n H u : Nat} (checks : Cover b T) (even : b%2=0)
    (scale : 7*n+267+30*5172 ≤ 30*b) (lo : 52≤n) (long : n≤H)
    (time : T ≤ n+42+H) (lane : Lane n H u 0) : 3*loadAt n H u ≤ n := by
  apply Nat.le_of_not_gt
  intro excess
  obtain ⟨j,small,a⟩ := early_excess lo long lane excess
  obtain ⟨i,lt,c,p⟩ := lane
  have par := meeting_parity (by omega) (by omega : j<n) lt a c
  exact no_entry checks time (by omega) (by omega) a

theorem full_odd {b T n H u N : Nat} (checks : Cover b T) (odd : b%2=1)
    (scale : N+5173≤b) (room : N<n) (long : 10≤H)
    (time : T ≤ n+42+H) (lane : Lane n H u 1) : 2*loadAt n H u + N ≤ n := by
  obtain ⟨i,lt,c,p⟩ := lane
  have clear (j : Nat) (small : j<N+1) : ¬ Arrives n H u j := by
    intro a
    have par := meeting_parity long (by omega : j<n) lt a c
    exact no_entry checks time (by omega) (by omega) a
  have := load_cap long room clear
  omega

def Recurring (p : Nat) := ∀ N, ∃ b T, N≤b ∧ b%2=p ∧ Cover b T

theorem recurring_iff {p : Nat} (hp : p<2) : Recurring p ↔ Excludes p := by
  constructor
  · intro tests y par s
    obtain ⟨b,T,large,q,c⟩ := tests (y.log2+5173)
    exact eliminate c (nonzero s) large (by omega) (s _)
  · intro ex N
    let b := 2*N+p
    obtain ⟨D,stab⟩ := stabilize (2^(b+7))
    have eq : b%2=p := by unfold b; omega
    refine ⟨b,b+6+max 99 D,by unfold b; omega,eq,?_⟩
    intro d le even h _
    refine ⟨0,code,D,by decide +kernel,by omega,?_⟩
    intro u nz size _ _ s
    exact ex u (by omega) (stab u ((Nat.log2_lt nz).mp (by omega)) s)

theorem odd_cover_iff : Recurring 1 ↔ OddDeficits := by
  rw [recurring_iff (by decide : 1<2),odd_iff,phase_iff]

theorem even_cover_iff : Recurring 0 ↔ EvenThird := by
  rw [recurring_iff (by decide : 0<2),even_iff,phase_iff]

theorem covers_iff_mass : Recurring 0 ∧ Recurring 1 ↔ MassDiverges := by
  rw [even_cover_iff,odd_cover_iff,split_counts]

#print axioms eliminate
#print axioms full_even
#print axioms full_odd
#print axioms covers_iff_mass
end Frame80
