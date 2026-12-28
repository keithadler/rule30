import Deadlines
open Ruliology.CellularAutomata
open Rule30ZeroBoundary Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge Adjacent
namespace MassFrontier

/-- A reset twelve ticks later forces the intervening two short gaps. -/
private theorem two_short {y j : Nat} (perm : Immortal y)
    (a : readBit y j = false) (b : readBit y (j+12) = false) :
    trace (iter F j y) 12 = block6 ++ block6 := by
  have even : j%2=0 := by
    by_cases e : j%2=0
    · exact e
    have bad := odd_read (h := j) (by omega) (perm _)
    rw [a] at bad
    contradiction
  have ok := survivesTo_shift_at_even_zero y (j/2) 13 (perm _)
  rw [show 2*(j/2)=j by omega] at ok
  have chk : (acceptedWords 13).all (fun w => decide
    (w[12]? = some false → w.take 12 = block6 ++ block6)) = true := by decide +kernel
  have law := List.all_eq_true.mp chk _ ((mem_acceptedWords_iff _ _).mpr
    ⟨trace_length _ _,(ok a).1⟩)
  rw [decide_eq_true_eq,trace_take _ _ _ (by decide),
    List.getElem?_eq_getElem (by rw [trace_length]; decide),trace_getElem _ _ _ (by decide),
    ← iter_F_add] at law
  exact law (congrArg some b)

/-- A zero in the sampled column guarantees the next two samples are ones. -/
theorem after_zero {y j : Nat} (perm : Immortal y) (a : readBit y j = false) :
    readBit y (j+4) = true ∧ readBit y (j+8) = true := by
  have even : j%2=0 := by
    by_cases e : j%2=0
    · exact e
    have bad := odd_read (h := j) (by omega) (perm _)
    rw [a] at bad
    contradiction
  have ok := survivesTo_shift_at_even_zero y (j/2) 9 (perm _)
  rw [show 2*(j/2)=j by omega] at ok
  have law : ∀ a b c d e f g h i : Bool,
      accept [a,b,c,d,e,f,g,h,i] = true → e = true ∧ i = true := by decide +kernel
  unfold readBit
  rw [iter_F_add,iter_F_add]
  let u := iter F j y
  exact law (readBit u 0) (readBit u 1) (readBit u 2) (readBit u 3)
    (readBit u 4) (readBit u 5) (readBit u 6) (readBit u 7) (readBit u 8) (ok a).1

/-- Quantitative bound before an extra mandatory position is required. -/
theorem twelve_bound {y : Nat} (perm : Immortal y) (s n : Nat)
    (zeros : ∀ i, i ≤ n → readBit y (s+12*i) = false) :
    12*n ≤ s + y.log2 + 24 := by
  have word (i : Nat) (hi : i < n) : trace (iter F (s+12*i) y) 12 = block6 ++ block6 :=
    two_short perm (zeros i (by omega)) (by rw [show s+12*i+12 = s+12*(i+1) by omega]; exact zeros _ hi)
  have edge : rowOfNat y (y.log2+1) = true := Nat.testBit_log2 (nonzero perm)
  have high : ∀ k, y.log2+1 < k → rowOfNat y k = false := by
    rintro (_|k) h
    · omega
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le Nat.lt_log2_self
        (Nat.pow_le_pow_right (by decide) (by omega : y.log2+1 ≤ k)))
  have h := jen_clock (by omega) edge high (T := s) (ℓ := 12*n-1) (P := 12) (by decide)
  suffices f : ∀ t, s ≤ t → t+12 ≤ s+(12*n-1) →
      zrow (rowOfNat y) (t+12) 1 = zrow (rowOfNat y) t 1 by
    have b := h f
    omega
  intro t ht he
  let i := (t-s)/12
  let r := (t-s)%12
  have lt : r < 12 := by unfold r; omega
  have hi : i+1 < n := by unfold i; omega
  have eq := congrArg (fun w : List Bool => w[r]?)
    ((word (i+1) hi).trans (word i (by omega)).symm)
  rw [List.getElem?_eq_getElem (by rw [trace_length]; exact lt),
    List.getElem?_eq_getElem (by rw [trace_length]; exact lt), trace_getElem _ _ _ lt,
    trace_getElem _ _ _ lt,← iter_F_add,← iter_F_add,
    show s+12*(i+1)+r=t+12 by unfold i r; omega,
    show s+12*i+r=t by unfold i r; omega] at eq
  simp only [zrow_rowOfNat_col1]
  exact Option.some.inj eq

/-- Cover just the marked samples of a single orbit. -/
def Marks (y : Nat) (f : Nat → Bool) := ∀ k, y.log2+1921 ≤ k → k%2=y.log2%2 →
  readBit y (2*k-y.log2-6) = true → f k = true

def occupied (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => occupied f n + (f n).toNat

theorem occ_le {f : Nat → Bool} {n m : Nat} (le : n ≤ m) :
    occupied f n ≤ occupied f m := by
  induction m with
  | zero => simp [show n = 0 by omega]
  | succ m ih =>
    by_cases e : n = m+1
    · subst n; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

theorem hit {f : Nat → Bool} {k : Nat} (h : f k = true) :
    occupied f k + 1 ≤ occupied f (k+1) := by
  rw [occupied,h]; exact Nat.le_refl _

theorem double_hit {f : Nat → Bool} {y k : Nat} (cov : Marks y f) (perm : Immortal y)
    (big : y.log2+1921 ≤ k) (par : k%2 = y.log2%2)
    (zero : readBit y (2*k-y.log2-6) = false) :
    occupied f k + 2 ≤ occupied f (k+5) := by
  obtain ⟨a,b⟩ := after_zero perm zero
  have h1 := hit (cov (k+2) (by omega) (by omega)
    (by rw [show 2*(k+2)-y.log2-6=2*k-y.log2-6+4 by omega]; exact a))
  have h2 := hit (cov (k+4) (by omega) (by omega)
    (by rw [show 2*(k+4)-y.log2-6=2*k-y.log2-6+8 by omega]; exact b))
  change occupied f (k+4) + 1 ≤ occupied f (k+5) at h2
  have m := occ_le (f := f) (show k ≤ k+2 by omega)
  have n := occ_le (f := f) (show k+2+1 ≤ k+4 by omega)
  omega

/-- Advance past the first extra hit. Every six-width jump before it
already paid for two hits. The final two-width jump pays for one. -/
theorem gain {y : Nat} (perm : Immortal y) (k : Nat)
    (big : y.log2+1921 ≤ k) (par : k%2 = y.log2%2) :
    ∃ m, k < m ∧ m ≤ 2*k+17 ∧ m%2 = y.log2%2 ∧
      ∀ f, Marks y f → m + 3*occupied f k + 1 ≤ k + 3*occupied f m := by
  let n := (2*k+18)/12+1
  have first : ∃ i, i ≤ n ∧ readBit y (2*k-y.log2-6+12*i) = true ∧
      ∀ j, j < i → readBit y (2*k-y.log2-6+12*j) = false := by
    have search (l : Nat) :
        (∀ j, j ≤ l → readBit y (2*k-y.log2-6+12*j) = false) ∨
        ∃ i, i ≤ l ∧ readBit y (2*k-y.log2-6+12*i) = true ∧
          ∀ j, j < i → readBit y (2*k-y.log2-6+12*j) = false := by
      induction l with
      | zero =>
        cases h : readBit y (2*k-y.log2-6+12*0)
        · exact .inl (fun j hj => by rw [show j=0 by omega]; exact h)
        · exact .inr ⟨0,by omega,h,fun _ a => by omega⟩
      | succ l ih =>
        rcases ih with old|⟨i,le,h,prev⟩
        · cases h : readBit y (2*k-y.log2-6+12*(l+1))
          · left
            intro j hj
            by_cases e : j = l+1
            · subst j; exact h
            · exact old j (by omega)
          · exact .inr ⟨l+1,by omega,h,fun j hj => old j (by omega)⟩
        · exact .inr ⟨i,by omega,h,prev⟩
    rcases search n with z|h
    · have := twelve_bound perm _ _ z
      unfold n at *; omega
    · exact h
  obtain ⟨i,le,one,prev⟩ := first
  refine ⟨k+6*i+2,by omega,by unfold n at le; omega,by omega,?_⟩
  intro f cov
  have prefixHits (j : Nat) (hj : j ≤ i) :
      occupied f k + 2*j ≤ occupied f (k+6*j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have v := double_hit cov (k := k+6*j) perm (by omega) (by omega)
        (by rw [show 2*(k+6*j)-y.log2-6=2*k-y.log2-6+12*j by omega]; exact prev _ hj)
      have a := occ_le (f := f) (show k+6*j+5 ≤ k+6*(j+1) by omega)
      have b := ih (by omega)
      omega
  have last := hit (cov (k+6*i) (by omega) (by omega)
    (by rw [show 2*(k+6*i)-y.log2-6=2*k-y.log2-6+12*i by omega]; exact one))
  have := prefixHits i (by omega)
  have := occ_le (f := f) (show k+6*i+1 ≤ k+6*i+2 by omega)
  omega

private theorem partial_run {f : Nat → Bool} {y : Nat} (cov : Marks y f) (perm : Immortal y)
    (d k : Nat) (big : y.log2+1921 ≤ k) (par : k%2 = y.log2%2) :
    3*occupied f k + d ≤ 3*occupied f (k+d) + 4 := by
  induction d using Nat.strongRecOn generalizing k with
  | ind d ih =>
    by_cases small : d ≤ 4
    · have := occ_le (f := f) (show k ≤ k+d by omega)
      omega
    cases e : readBit y (2*k-y.log2-6)
    · have a := double_hit cov perm big par e
      by_cases six : 6 ≤ d
      · have b := occ_le (f := f) (show k+5 ≤ k+6 by omega)
        have c := ih (d-6) (by omega) (k+6) (by omega) (by omega)
        rw [show k+6+(d-6)=k+d by omega] at c
        omega
      · rw [show d=5 by omega]; omega
    · have a := hit (cov k big par e)
      have b := occ_le (f := f) (show k+1 ≤ k+2 by omega)
      have c := ih (d-2) (by omega) (k+2) (by omega) (by omega)
      rw [show k+2+(d-2)=k+d by omega] at c
      omega

/-- Logarithmic excess over one third. Uniform over all covers, even
if the deadline and the cover are chosen separately at each n. -/
theorem pressure {y : Nat} (perm : Immortal y) (r n : Nat)
    (large : 2^r * (y.log2+1939) ≤ n+17) (f : Nat → Bool) (cov : Marks y f) :
    n+r ≤ 3*occupied f n + y.log2+1926 := by
  have iterGain (i : Nat) : ∃ k, y.log2+1921 ≤ k ∧ k%2 = y.log2%2 ∧
      k+17 ≤ 2^i * (y.log2+1939) ∧ k+i ≤ 3*occupied f k+y.log2+1922 := by
    induction i with
    | zero =>
      rw [Nat.pow_zero,Nat.one_mul]
      exact ⟨y.log2+1922,by omega,by omega,by omega,by omega⟩
    | succ i ih =>
      obtain ⟨k,big,par,b,h⟩ := ih
      obtain ⟨m,gt,bound,e,step⟩ := gain perm k big par
      have := step f cov
      rw [Nat.pow_succ,Nat.mul_comm (2^i) 2,Nat.mul_assoc]
      exact ⟨m,by omega,e,by omega,by omega⟩
  obtain ⟨k,big,par,b,h⟩ := iterGain r
  have tail := partial_run cov perm (n-k) k big par
  rw [Nat.add_sub_of_le (by omega : k ≤ n)] at tail
  omega

/-- Widths excluded by the mask below n must have a finite certificate.
No evidence is needed at any of the widths retained in the mask. -/
def MaskOK (n H : Nat) (f : Nat → Bool) :=
  ∀ k, k < n → f k = false → cleared k H

theorem mask_pressure {y : Nat} (perm : Immortal y) (r n : Nat)
    (large : 2^r * (y.log2+1939) ≤ n+17) {H : Nat} {f : Nat → Bool}
    (ok : MaskOK n H f) : n+r ≤ 3*occupied f n + y.log2+1926 := by
  let g := fun k => if k<n then f k else true
  have cov : Marks y g := by
    intro k big par tick
    have bad := forced_at_read perm k big par tick
    unfold g
    split
    · rename_i lt
      cases e : f k
      · exact False.elim ((cleared_iff k).mp ⟨H,ok k lt e⟩ bad)
      · rfl
    · rfl
  have agree (j : Nat) (le : j ≤ n) : occupied g j = occupied f j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [occupied,occupied,ih (by omega),show g j = f j by simp [g,show j<n by omega]]
  rw [← agree n (by omega)]
  exact pressure perm r n large g cov

/-- Even a single sparse certificate excludes all permanent seeds with
top index at most b, if its size meets the explicit bound. -/
theorem finite_exclusion {b r n H : Nat} {f : Nat → Bool}
    (large : 2^r*(b+1939) ≤ n+17) (ok : MaskOK n H f)
    (sparse : 3*occupied f n + b + 1926 < n+r)
    {y : Nat} (small : y.log2 ≤ b) : ∃ h, ¬ SurvivesTo y h := by
  apply Classical.byContradiction
  intro no
  have perm : Immortal y := fun h => Classical.byContradiction (fun bad => no ⟨h,bad⟩)
  have bound := Nat.le_trans
    (Nat.mul_le_mul_left (2^r) (Nat.add_le_add_right small 1939)) large
  have := mask_pressure perm r n bound ok
  omega

private theorem all_clear (term : FiniteSeedsTerminate) (n : Nat) :
    ∃ H, MaskOK n H (fun _ => false) := by
  induction n with
  | zero => exact ⟨0,fun k hk => by omega⟩
  | succ n ih =>
    obtain ⟨h,prev⟩ := ih
    have free : ¬ForcedAt n := by
      rintro ⟨x,_,perm⟩
      obtain ⟨b,bad⟩ := term (x+2^n)
      exact bad (perm b)
    obtain ⟨b,last⟩ := (cleared_iff _).mpr free
    refine ⟨max h b,fun k lt _ x small p s => ?_⟩
    by_cases e : k = n
    · subst k; exact last x small p (survivesTo_mono (by omega) s)
    · exact prev k (by omega) rfl x small p (survivesTo_mono (by omega) s)

/-- A single absolute additive allowance is permitted, independently of n. -/
def SparseMasks := ∃ C : Nat, ∀ N, ∃ n H f,
    N ≤ n ∧ MaskOK n H f ∧ 3 * occupied f n ≤ n + C

theorem sparse_iff_mass : SparseMasks ↔ MassDiverges := by
  rw [← finite_seeds_terminate_iff_mass_diverges]
  constructor
  · rintro ⟨C,masks⟩ y
    let r := C+y.log2+1927
    obtain ⟨n,H,f,big,ok,few⟩ := masks (2^r*(y.log2+1939))
    exact finite_exclusion (b := y.log2) (r := r) (by omega) ok
      (by unfold r; omega) (Nat.le_refl _)
  · intro term
    refine ⟨0,fun N => ?_⟩
    obtain ⟨H,ok⟩ := all_clear term N
    have empty (i : Nat) : occupied (fun _ => false) i = 0 := by
      induction i with
      | zero => rfl
      | succ i ih => rw [occupied,ih]; rfl
    exact ⟨N,H,_,by omega,ok,by rw [empty]; omega⟩

theorem sparse_iff_windows : SparseMasks ↔
    ∀ N, ∃ L, N ≤ L ∧ ∀ k, L ≤ k → k < L+4 → ¬ ForcedAt k :=
  sparse_iff_mass.trans gap_iff_mass.symm

#print axioms pressure
#print axioms mask_pressure
#print axioms finite_exclusion
#print axioms sparse_iff_windows
end MassFrontier
