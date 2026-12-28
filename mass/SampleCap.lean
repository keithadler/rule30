import FinitePressure
open Ruliology.CellularAutomata Rule30ZeroBoundary Rule30ZeroBoundary.IntegerForm
open Rule30ZeroCoastBridge Adjacent MassFrontier FiniteTransfer
namespace SampleCap

/-- Of the widths reaching u, retain those matching the chosen source's
parity and six-back reading, beginning at its own width. -/
def sample (n H u y k : Nat) : Bool :=
  decide (y.log2 ≤ k ∧ k%2=y.log2%2 ∧ readBit y (2*k-y.log2-6) = true ∧ Arrives n H u k)

def count (n H u y : Nat) := occupied (sample n H u y) n

theorem subset (n H u y : Nat) : count n H u y ≤ loadAt n H u := by
  have aux (i : Nat) : occupied (sample n H u y) i ≤
      occupied (fun k => decide (Arrives n H u k)) i := by
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih =>
      rw [occupied,occupied]
      apply Nat.add_le_add ih
      cases h : sample n H u y i with
      | false => exact Nat.zero_le _
      | true =>
        have a : Arrives n H u i := (of_decide_eq_true h).2.2.2
        simp [a]
  exact aux n

theorem lower {n H j u y : Nat} (long : n ≤ H) (src : Source n H j u y)
    (r : Nat) (scale : 2^r * (j+1939) ≤ n+17) :
    n+r ≤ 3*count n H u y + j+1926 := by
  obtain ⟨nz,size,s,meet⟩ := src
  let f := sample n H u y
  let g := fun k => if k<n then f k else true
  have mark : Marks y g := by
    intro k big par tick
    unfold g
    split
    · rename_i lt
      apply decide_eq_true
      refine ⟨by omega,par,tick,?_⟩
      rw [size] at big par tick
      exact transfer_seed long nz size s meet (by omega) lt par tick
    · rfl
  have eq (i : Nat) (le : i ≤ n) : occupied g i = occupied f i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [occupied,occupied,ih (by omega),show g i = f i by simp [g,show i<n by omega]]
  have ans := FinitePressure.bound nz r n (survivesTo_mono (by omega) s)
    (by rw [size]; exact scale) g mark
  rw [size,eq n (by omega)] at ans
  exact ans

set_option maxHeartbeats 1000000
private theorem two_long {y j : Nat} (perm : SurvivesTo y (j+21))
    (a : readBit y j = false) (b : readBit y (j+20) = false) :
    trace (iter F j y) 20 = block10 ++ block10 := by
  have even : j%2=0 := by
    by_cases e : j%2=0
    · exact e
    have bad := odd_read (h := j) (by omega) (survivesTo_mono (by omega) perm)
    rw [a] at bad
    contradiction
  have ok := survivesTo_shift_at_even_zero y (j/2) 21 (survivesTo_mono (by omega) perm)
  rw [show 2*(j/2)=j by omega] at ok
  have chk : (acceptedWords 21).all (fun w => decide
    (w[20]? = some false → w.take 20 = block10 ++ block10)) = true := by decide +kernel
  have law := List.all_eq_true.mp chk _ ((mem_acceptedWords_iff _ _).mpr
    ⟨trace_length _ _,(ok a).1⟩)
  rw [decide_eq_true_eq,trace_take _ _ _ (by decide),
    List.getElem?_eq_getElem (by rw [trace_length]; decide),trace_getElem _ _ _ (by decide),
    ← iter_F_add] at law
  exact law (congrArg some b)

private theorem twenty {y : Nat} (nz : y ≠ 0) (s n : Nat) (perm : SurvivesTo y (s+20*n+1))
    (zeros : ∀ i, i ≤ n → readBit y (s+20*i) = false) :
    20*n ≤ s + y.log2 + 40 := by
  have word (i : Nat) (hi : i < n) : trace (iter F (s+20*i) y) 20 = block10 ++ block10 :=
    two_long (survivesTo_mono (by omega) perm) (zeros i (by omega)) (by rw [show s+20*i+20 = s+20*(i+1) by omega]; exact zeros _ hi)
  have edge : rowOfNat y (y.log2+1) = true := Nat.testBit_log2 nz
  have high : ∀ k, y.log2+1 < k → rowOfNat y k = false := by
    rintro (_|k) h
    · omega
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le Nat.lt_log2_self
        (Nat.pow_le_pow_right (by decide) (by omega : y.log2+1 ≤ k)))
  have h := jen_clock (by omega) edge high (T := s) (ℓ := 20*n-1) (P := 20) (by decide)
  suffices f : ∀ t, s ≤ t → t+20 ≤ s+(20*n-1) →
      zrow (rowOfNat y) (t+20) 1 = zrow (rowOfNat y) t 1 by
    have b := h f
    omega
  intro t ht he
  let i := (t-s)/20
  let r := (t-s)%20
  have lt : r < 20 := by unfold r; omega
  have hi : i+1 < n := by unfold i; omega
  have eq := congrArg (fun w : List Bool => w[r]?)
    ((word (i+1) hi).trans (word i (by omega)).symm)
  rw [List.getElem?_eq_getElem (by rw [trace_length]; exact lt),
    List.getElem?_eq_getElem (by rw [trace_length]; exact lt), trace_getElem _ _ _ lt,
    trace_getElem _ _ _ lt,← iter_F_add,← iter_F_add,
    show s+20*(i+1)+r=t+20 by unfold i r; omega,
    show s+20*i+r=t by unfold i r; omega] at eq
  simp only [zrow_rowOfNat_col1]
  exact Option.some.inj eq

private theorem pairs {f : Nat → Bool} (off : ∀ i, i%2=1 → f i=false)
    {k : Nat} (even : k%2=0) (d : Nat) :
    occupied f (k+2*d) ≤ occupied f k + d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show k+2*(d+1)=k+2*d+1+1 by omega,occupied,off _ (by omega),occupied]
    cases f (k+2*d) <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

/-- From a reset, any short block pays at least the full two-fifths
rate. An early next reset saves at least one unit of the scaled score. -/
private theorem block {f : Nat → Bool} (off : ∀ i, i%2=1 → f i=false)
    {k l : Nat} (even : k%2=0) (zero : f k=false) (lt : k<l) (le : l≤k+10) :
    5*occupied f l + 2*k + (if l≤k+8 then 1 else 0) ≤ 5*occupied f k + 2*l + 2*(l%2) := by
  have two : occupied f (k+2) = occupied f k := by
    rw [occupied,off _ (by omega),occupied,zero]; rfl
  by_cases small : l≤k+2
  · have h := occ_le (f := f) small
    split <;> omega
  let d := (l-k-1)/2
  have p := pairs off (k := k+2) (by omega) d
  have m := occ_le (f := f) (show l≤k+2+2*d by unfold d; omega)
  unfold d at *
  have : l = k+2*d+1 ∨ l = k+2*d+2 := by unfold d; omega
  unfold d at this
  rcases this with h|h <;> split <;> omega

private def Reset (y k : Nat) := k%2=0 ∧ readBit y (2*k-y.log2-6) = false

private theorem next {n y k : Nat} (even : y.log2%2=0)
    (s : SurvivesTo y (2*n+42-y.log2)) (big : y.log2+6 ≤ 2*k) (le : k≤n)
    (par : k%2=0) : ∃ l, k<l ∧ l≤k+10 ∧ Reset y l := by
  obtain ⟨i,hi,h⟩ := reset_in_five (j := 2*k-y.log2-6+4) (by omega)
    (survivesTo_mono (by omega) s)
  exact ⟨k+2+2*i,by omega,by omega,by omega,by
    rw [show 2*(k+2+2*i)-y.log2-6=2*k-y.log2-6+4+4*i by omega]; exact h⟩

private theorem run {n y : Nat} {f : Nat → Bool} (even : y.log2%2=0)
    (s : SurvivesTo y (2*n+42-y.log2)) (off : ∀ i, i%2=1 → f i=false)
    (miss : ∀ i, Reset y i → f i=false) (k : Nat) (big : y.log2+6 ≤ 2*k)
    (le : k≤n) (a : Reset y k) :
    5*occupied f n + 2*k ≤ 5*occupied f k + 2*n + 2*(n%2) := by
  induction h : n-k using Nat.strongRecOn generalizing k with
  | ind d ih =>
    by_cases stop : k=n
    · subst k; omega
    obtain ⟨l,lt,lim,b⟩ := next even s big le a.1
    by_cases done : n≤l
    · have p := block off a.1 (miss k a) (show k<n by omega) (by omega)
      omega
    have p := block off a.1 (miss k a) lt lim
    have el := b.1
    have q := ih (n-l) (by omega) l (by omega) (by omega) b rfl
    omega

private theorem save {n y : Nat} {f : Nat → Bool} (nz : y ≠ 0) (even : y.log2%2=0)
    (s : SurvivesTo y (2*n+42-y.log2)) (off : ∀ i, i%2=1 → f i=false)
    (miss : ∀ i, Reset y i → f i=false) (k : Nat) (big : y.log2+6 ≤ 2*k)
    (room : 2*k+27 ≤ n) (a : Reset y k) :
    ∃ l, k<l ∧ l≤2*k+27 ∧ Reset y l ∧
      5*occupied f l + 2*k + 1 ≤ 5*occupied f k + 2*l := by
  apply Classical.byContradiction
  intro no
  let m := (2*k+34)/20+1
  have lim : 2*k+34 < 20*m ∧ 10*m ≤ k+27 := by unfold m; omega
  have chain (i : Nat) (hi : i≤m) : Reset y (k+10*i) ∧
      5*occupied f (k+10*i) + 2*k ≤ 5*occupied f k + 2*(k+10*i) := by
    induction i with
    | zero => simpa using (show Reset y k ∧ 5*occupied f k + 2*k ≤ 5*occupied f k + 2*k from ⟨a,Nat.le_refl _⟩)
    | succ i ih =>
      obtain ⟨z,p⟩ := ih (by omega)
      obtain ⟨l,lt,le,b⟩ := next even s (k := k+10*i) (by omega) (by omega) z.1
      have q := block off z.1 (miss _ z) lt le
      have el := b.1
      by_cases short : l≤k+10*i+8
      · rw [ite_eq_left short] at q
        exact False.elim (no ⟨l,by omega,by omega,b,by omega⟩)
      have ek := a.1
      rw [show k+10*(i+1)=l by omega]
      exact ⟨b,by omega⟩
  have h := twenty nz (2*k-y.log2-6) m (survivesTo_mono (by omega) s) (by
    intro i hi
    rw [show 2*k-y.log2-6+20*i=2*(k+10*i)-y.log2-6 by omega]
    exact (chain i hi).1.2)
  omega

theorem upper {n H j u y : Nat} (long : n ≤ H) (src : Source n H j u y)
    (even : j%2=0) (big : 6≤j) (r : Nat) (scale : 2^r*(j+35) ≤ n+27) :
    5*count n H u y + 2*j + r ≤ 2*n + 4 + 2*(n%2) := by
  obtain ⟨nz,size,surv,_⟩ := src
  subst j
  let f := sample n H u y
  have s : SurvivesTo y (2*n+42-y.log2) := survivesTo_mono (by omega) surv
  have off (i : Nat) (hi : i%2=1) : f i=false := by
    apply decide_eq_false
    rintro ⟨_,par,_⟩
    omega
  have miss (i : Nat) (a : Reset y i) : f i=false := by
    apply decide_eq_false
    rintro ⟨_,_,tick,_⟩
    rw [a.2] at tick
    contradiction
  have empty (i : Nat) (hi : i≤y.log2) : occupied f i=0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have no : f i=false := decide_eq_false (fun a => Nat.not_lt_of_ge a.1 hi)
      rw [occupied,no,ih (by omega)]; rfl
  have grow (i : Nat) (le : 2^i*(y.log2+35) ≤ n+27) :
      ∃ k, y.log2≤k ∧ k+27≤2^i*(y.log2+35) ∧ Reset y k ∧
        5*occupied f k + 2*y.log2 + i ≤ 2*k+4 := by
    induction i with
    | zero =>
      simp only [Nat.pow_zero,Nat.one_mul] at le ⊢
      obtain ⟨i,hi,h⟩ := reset_in_five (j := y.log2-6) (by omega)
        (survivesTo_mono (by omega) s)
      have p := pairs off even i
      rw [empty _ (Nat.le_refl _)] at p
      refine ⟨y.log2+2*i,by omega,by omega,⟨by omega,?_⟩,by omega⟩
      rw [show 2*(y.log2+2*i)-y.log2-6=y.log2-6+4*i by omega]
      exact h
    | succ i ih =>
      rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc] at le ⊢
      obtain ⟨k,lo,hi,a,p⟩ := ih (by omega)
      obtain ⟨l,lt,lim,b,q⟩ := save nz even s off miss k (by omega) (by omega) a
      exact ⟨l,by omega,by omega,b,by omega⟩
  obtain ⟨k,lo,hi,a,p⟩ := grow r scale
  have last := run even s off miss k (by omega) (by omega) a
  change 5*occupied f n + 2*y.log2 + r ≤ _
  omega

#print axioms subset
#print axioms upper
#print axioms lower
end SampleCap
