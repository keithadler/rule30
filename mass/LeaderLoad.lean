import EarlyProbe
open Ruliology.CellularAutomata
open Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge MassFrontier Adjacent
namespace FiniteTransfer

theorem odd_saturation {n H j u : Nat} (long : n ≤ H) (a : Arrives n H u j)
    (odd : j%2=1) : n ≤ 2*loadAt n H u + j+1888 := by
  classical
  let f := fun k => decide (Arrives n H u k)
  have aux (m : Nat) (le : m ≤ n) : m ≤ 2*occupied f m + j+1887 + m%2 := by
    induction m with
    | zero => omega
    | succ m ih =>
      specialize ih (by omega)
      rw [occupied]
      by_cases far : j+1887 ≤ m
      · by_cases ko : m%2=1
        · have hit : f m = true := decide_eq_true (odd_fill long a far le odd ko)
          rw [hit,Bool.toNat_true]
          omega
        · omega
      · omega
  change n ≤ 2*occupied f n + j+1888
  have := aux n (Nat.le_refl _)
  omega

theorem stabilize (B : Nat) : ∃ T, ∀ z, z<B → SurvivesTo z T → Immortal z := by
  induction B with
  | zero => exact ⟨0,fun z lt => by omega⟩
  | succ B ih =>
    obtain ⟨T,ok⟩ := ih
    by_cases live : Immortal B
    · refine ⟨T,fun z lt s => ?_⟩
      by_cases e : z=B
      · exact e.symm ▸ live
      · exact ok z (by omega) s
    · obtain ⟨h,bad⟩ : ∃ h, ¬SurvivesTo B h :=
        Classical.byContradiction (fun no => live (fun h =>
          Classical.byContradiction (fun fail => no ⟨h,fail⟩)))
      refine ⟨T+h,fun z lt s => ?_⟩
      by_cases e : z=B
      · subst z
        exact False.elim (bad (survivesTo_mono (by omega) s))
      · exact ok z (by omega) (survivesTo_mono (by omega) s)

/-- The even allowance d can grow with n, provided n / 2^d is unbounded. -/
def LightFirst : Prop := ∀ N, ∃ n H d : Nat, 2^d * (N+1) ≤ n ∧ n ≤ H ∧
    ∀ j u, First n H j u → (j%2=0 → 3*loadAt n H u ≤ n+d) ∧
      (j%2=1 → 2*loadAt n H u + N ≤ n)

theorem light_first_iff : LightFirst ↔ MassDiverges := by
  constructor
  · intro tests
    apply finite_seeds_terminate_iff_mass_diverges.mp
    intro y
    apply Classical.byContradiction
    intro no
    have perm : Immortal y := fun h => Classical.byContradiction (fun bad => no ⟨h,bad⟩)
    obtain ⟨k,_,_,x,p,s⟩ := dense_forced perm (y.log2+1921) (Nat.le_refl _)
    obtain ⟨T,stab⟩ := stabilize (2^(k+1))
    let N := 2^(k+1927)*(k+1939)+T+k+2000
    obtain ⟨n,H,d,scale,long,test⟩ := tests N
    have room := Nat.le_trans (Nat.le_mul_of_pos_left (N+1)
      (Nat.pow_pos (by decide : 0 < 2))) scale
    have lim : T+k+2000 ≤ N := by unfold N; omega
    let v := iter F (n+42-k) (x+2^k)
    have nz : x+2^k ≠ 0 := nonzero s
    have size : (x+2^k).log2 = k :=
      (Nat.log2_eq_iff nz).mpr ⟨by omega,(add_two_pow_mod_and_bits p.2.1).1⟩
    have top := (Rule30PeriodTwoWidth13.iter_top _ nz (n+42-k)).1
    rw [size,show k+(n+42-k)=n+42 by omega] at top
    obtain ⟨big,small,a,c,low,_,prev,dead,_⟩ := p
    have e : Entry n H k v := ⟨by omega,top,x,small,big,a,c,low,prev,dead,s _,rfl⟩
    obtain ⟨j,u,first⟩ := first_exists ⟨k,v,e⟩
    have jk := first.2.1 k v e
    obtain ⟨even,odd⟩ := test j u first
    by_cases parity : j%2=1
    · have := odd_saturation long first.1.2.2 parity
      specialize odd parity
      omega
    specialize even (by omega)
    obtain ⟨z,nz',sz,surv,atU⟩ := source_exists first.1.2.2
    have smallZ := (Nat.log2_lt nz').mp (by omega : z.log2 < k+1)
    have live := stab z smallZ (survivesTo_mono (by omega) surv)
    have large : 2^(d+(k+1927))*(z.log2+1939) ≤ n+17 := by
      rw [Nat.pow_add,Nat.mul_assoc]
      have m := Nat.mul_le_mul_left (2^(k+1927)) (show z.log2+1939 ≤ k+1939 by omega)
      apply Nat.le_trans _ (Nat.le_trans scale (Nat.le_add_right n 17))
      apply Nat.mul_le_mul_left
      apply Nat.le_trans m
      exact Nat.le_trans (Nat.le_add_right _ T) (Nat.le_trans (Nat.le_add_right _ k)
        (Nat.le_trans (Nat.le_add_right _ 2000) (Nat.le_add_right _ 1)))
    have lower := (joint_pressure live _ n H large).2
    rw [sz,atU] at lower
    omega
  · intro md n
    obtain ⟨H,kill⟩ := md (n+2)
    refine ⟨n+1,n+1+H,0,by simp,by omega,?_⟩
    rintro j u ⟨⟨lt,_,x,small,_,_,_,_,_,_,s,_⟩,_⟩
    have bound (a : Nat) : popcount ((x+2^j) % 2^a) ≤ a := by
      induction a with
      | zero => simp [Nat.mod_one,popcount_zero]
      | succ a ih => rw [popcount_mod_pow2_succ]; split <;> omega
    have wt := bound (j+1)
    rw [Nat.mod_eq_of_lt (add_two_pow_mod_and_bits small).1] at wt
    exact False.elim (kill _ (by omega) (survivesTo_mono (by omega) s))

theorem light_first_iff_shared : LightFirst ↔ SparseMeetings :=
  light_first_iff.trans sparse_meetings_iff.symm

#print axioms odd_saturation
#print axioms light_first_iff_shared
end FiniteTransfer
