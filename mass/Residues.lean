import ForcedSwitch
open Ruliology.CellularAutomata
open Rule30ZeroBoundary Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge Adjacent
namespace MassFrontier

/-- Between resets twenty ticks apart the only possible gaps are 10+10. -/
private theorem twenty {y j : Nat} (perm : Immortal y)
    (a : readBit y j = false) (b : readBit y (j+20) = false) :
    trace (iter F j y) 20 = block10 ++ block10 := by
  have even : j%2=0 := by
    by_cases e : j%2=0
    · exact e
    have bad := odd_read (h := j) (by omega) (perm _)
    rw [a] at bad
    contradiction
  have ok := survivesTo_shift_at_even_zero y (j/2) 21 (perm _)
  rw [show 2*(j/2)=j by omega] at ok
  have chk : (acceptedWords 21).all (fun w => decide
    (w[20]? = some false → w.take 20 = block10 ++ block10)) = true := by decide +kernel
  have law := List.all_eq_true.mp chk _ ((mem_acceptedWords_iff _ _).mpr
    ⟨trace_length _ _,(ok a).1⟩)
  rw [decide_eq_true_eq,trace_take _ _ _ (by decide),
    List.getElem?_eq_getElem (by rw [trace_length]; decide),trace_getElem _ _ _ (by decide),
    ← iter_F_add] at law
  exact law (congrArg some b)

/-- A progression of step 20 cannot consist entirely of resets. -/
theorem no_lane {y : Nat} (perm : Immortal y) (s : Nat)
    (all : ∀ i, readBit y (s+20*i) = false) : False := by
  have word (i : Nat) : trace (iter F (s+20*i) y) 20 = block10 ++ block10 :=
    twenty perm (all i) (by rw [show s+20*i+20 = s+20*(i+1) by omega]; exact all _)
  have edge : rowOfNat y (y.log2+1) = true := Nat.testBit_log2 (nonzero perm)
  have high : ∀ k, y.log2+1 < k → rowOfNat y k = false := by
    rintro (_|k) h
    · omega
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le Nat.lt_log2_self
        (Nat.pow_le_pow_right (by decide) (by omega : y.log2+1 ≤ k)))
  apply col_not_eventually_periodic (by omega) edge high
  refine ⟨s,20,by decide,?_⟩
  intro t ht
  let i := (t-s)/20
  let r := (t-s)%20
  have lt : r < 20 := by unfold r; omega
  have eq := congrArg (fun w : List Bool => w[r]?) ((word (i+1)).trans (word i).symm)
  rw [List.getElem?_eq_getElem (by rw [trace_length]; exact lt),
    List.getElem?_eq_getElem (by rw [trace_length]; exact lt), trace_getElem _ _ _ lt,
    trace_getElem _ _ _ lt,← iter_F_add,← iter_F_add,
    show s+20*(i+1)+r=t+20 by unfold i r; omega,
    show s+20*i+r=t by unfold i r; omega] at eq
  simp only [zrow_rowOfNat_col1]
  exact Option.some.inj eq

theorem forced_mod_ten {y : Nat} (perm : Immortal y) (r : Nat)
    (par : r%2 = y.log2%2) (N : Nat) :
    ∃ k, N ≤ k ∧ k%10 = r%10 ∧ ForcedAt k := by
  let a := r+10*(N+y.log2+1921)
  have big : y.log2+1921 ≤ a ∧ N ≤ a := by unfold a; omega
  apply Classical.byContradiction
  intro none
  apply no_lane perm (2*a-y.log2-6)
  intro i
  cases e : readBit y (2*a-y.log2-6+20*i) with
  | false => rfl
  | true =>
    apply False.elim
    apply none
    refine ⟨a+10*i,by omega,by unfold a; omega,?_⟩
    apply forced_at_read perm _ (by omega) (by unfold a; omega)
    rwa [show 2*(a+10*i)-y.log2-6=2*a-y.log2-6+20*i by omega]

/-- Choose any two consecutive residues, including 9 and 0. -/
theorem two_residues_iff (r : Nat) :
    (∃ N, ∀ k, N ≤ k → (k%10 = r%10 ∨ k%10 = (r+1)%10) → ¬ ForcedAt k) ↔
      MassDiverges := by
  rw [← finite_seeds_terminate_iff_mass_diverges]
  constructor
  · rintro ⟨N,stop⟩ y
    apply Classical.byContradiction
    intro no
    have perm : Immortal y := fun h => Classical.byContradiction (fun bad => no ⟨h,bad⟩)
    by_cases p : r%2 = y.log2%2
    · obtain ⟨k,le,m,bad⟩ := forced_mod_ten perm r p N
      exact stop k le (.inl m) bad
    · obtain ⟨k,le,m,bad⟩ := forced_mod_ten perm (r+1) (by omega) N
      exact stop k le (.inr m) bad
  · intro term
    refine ⟨0,?_⟩
    rintro k _ _ ⟨x,_,perm⟩
    obtain ⟨h,dead⟩ := term (x+2^k)
    exact dead (perm h)

#print axioms forced_mod_ten
#print axioms two_residues_iff
end MassFrontier
