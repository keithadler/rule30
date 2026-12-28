import LeaderLoad
open Ruliology.CellularAutomata Rule30ZeroBoundary Rule30ZeroBoundary.IntegerForm
open Rule30ZeroCoastBridge Adjacent MassFrontier FiniteTransfer
namespace FinitePressure
-- Finite-horizon adaptation of MassFrontier.Pressure.
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
private theorem two_short {y j : Nat} (perm : SurvivesTo y (j+13))
    (a : readBit y j = false) (b : readBit y (j+12) = false) :
    trace (iter F j y) 12 = block6 ++ block6 := by
  have even : j%2=0 := by
    by_cases e : j%2=0
    · exact e
    have bad := odd_read (h := j) (by omega) (survivesTo_mono (by omega) perm)
    rw [a] at bad
    contradiction
  have ok := survivesTo_shift_at_even_zero y (j/2) 13 (survivesTo_mono (by omega) perm)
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
private theorem following {y j : Nat} (perm : SurvivesTo y (j+9)) (a : readBit y j = false) :
    readBit y (j+4) = true ∧ readBit y (j+8) = true := by
  have even : j%2=0 := by
    by_cases e : j%2=0
    · exact e
    have bad := odd_read (h := j) (by omega) (survivesTo_mono (by omega) perm)
    rw [a] at bad
    contradiction
  have ok := survivesTo_shift_at_even_zero y (j/2) 9 (survivesTo_mono (by omega) perm)
  rw [show 2*(j/2)=j by omega] at ok
  have law : ∀ a b c d e f g h i : Bool,
      accept [a,b,c,d,e,f,g,h,i] = true → e = true ∧ i = true := by decide +kernel
  unfold readBit
  rw [iter_F_add,iter_F_add]
  let u := iter F j y
  exact law (readBit u 0) (readBit u 1) (readBit u 2) (readBit u 3)
    (readBit u 4) (readBit u 5) (readBit u 6) (readBit u 7) (readBit u 8) (ok a).1

/-- Quantitative bound before an extra mandatory position is required. -/
private theorem twelve {y : Nat} (nz : y ≠ 0) (s n : Nat) (perm : SurvivesTo y (s+12*n+1))
    (zeros : ∀ i, i ≤ n → readBit y (s+12*i) = false) :
    12*n ≤ s + y.log2 + 24 := by
  have word (i : Nat) (hi : i < n) : trace (iter F (s+12*i) y) 12 = block6 ++ block6 :=
    two_short (survivesTo_mono (by omega) perm) (zeros i (by omega)) (by rw [show s+12*i+12 = s+12*(i+1) by omega]; exact zeros _ hi)
  have edge : rowOfNat y (y.log2+1) = true := Nat.testBit_log2 nz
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

private theorem twoHits {f : Nat → Bool} {y k : Nat} (cov : Marks y f) (perm : SurvivesTo y (2*k-y.log2-6+9))
    (big : y.log2+1921 ≤ k) (par : k%2 = y.log2%2)
    (zero : readBit y (2*k-y.log2-6) = false) :
    occupied f k + 2 ≤ occupied f (k+5) := by
  obtain ⟨a,b⟩ := following perm zero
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
private theorem advance {y : Nat} (nz : y ≠ 0) (k : Nat) (perm : SurvivesTo y (4*k+64-y.log2))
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
    · have := twelve nz _ _ (survivesTo_mono (by unfold n; omega) perm) z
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
      have v := twoHits cov (k := k+6*j) (survivesTo_mono (by unfold n at le; omega) perm) (by omega) (by omega)
        (by rw [show 2*(k+6*j)-y.log2-6=2*k-y.log2-6+12*j by omega]; exact prev _ hj)
      have a := occ_le (f := f) (show k+6*j+5 ≤ k+6*(j+1) by omega)
      have b := ih (by omega)
      omega
  have last := hit (cov (k+6*i) (by omega) (by omega)
    (by rw [show 2*(k+6*i)-y.log2-6=2*k-y.log2-6+12*i by omega]; exact one))
  have := prefixHits i (by omega)
  have := occ_le (f := f) (show k+6*i+1 ≤ k+6*i+2 by omega)
  omega

private theorem partial_run {f : Nat → Bool} {y : Nat} (cov : Marks y f) (d k : Nat) (perm : SurvivesTo y (2*(k+d)+20-y.log2)) (big : y.log2+1921 ≤ k) (par : k%2 = y.log2%2) :
    3*occupied f k + d ≤ 3*occupied f (k+d) + 4 := by
  induction d using Nat.strongRecOn generalizing k with
  | ind d ih =>
    by_cases small : d ≤ 4
    · have := occ_le (f := f) (show k ≤ k+d by omega)
      omega
    cases e : readBit y (2*k-y.log2-6)
    · have a := twoHits cov (survivesTo_mono (by omega) perm) big par e
      by_cases six : 6 ≤ d
      · have b := occ_le (f := f) (show k+5 ≤ k+6 by omega)
        have c := ih (d-6) (by omega) (k+6) (survivesTo_mono (by omega) perm) (by omega) (by omega)
        rw [show k+6+(d-6)=k+d by omega] at c
        omega
      · rw [show d=5 by omega]; omega
    · have a := hit (cov k big par e)
      have b := occ_le (f := f) (show k+1 ≤ k+2 by omega)
      have c := ih (d-2) (by omega) (k+2) (survivesTo_mono (by omega) perm) (by omega) (by omega)
      rw [show k+2+(d-2)=k+d by omega] at c
      omega

/-- Logarithmic excess over one third. Uniform over all covers, even
if the deadline and the cover are chosen separately at each n. -/
theorem bound {y : Nat} (nz : y ≠ 0) (r n : Nat) (perm : SurvivesTo y (2*n+42-y.log2))
    (large : 2^r * (y.log2+1939) ≤ n+17) (f : Nat → Bool) (cov : Marks y f) :
    n+r ≤ 3*occupied f n + y.log2+1926 := by
  have iterGain (i : Nat) (room : 2^i * (y.log2+1939) ≤ n+17) : ∃ k, y.log2+1921 ≤ k ∧ k%2 = y.log2%2 ∧
      k+17 ≤ 2^i * (y.log2+1939) ∧ k+i ≤ 3*occupied f k+y.log2+1922 := by
    induction i with
    | zero =>
      rw [Nat.pow_zero,Nat.one_mul]
      exact ⟨y.log2+1922,by omega,by omega,by omega,by omega⟩
    | succ i ih =>
      rw [Nat.pow_succ,Nat.mul_comm (2^i) 2,Nat.mul_assoc] at room
      obtain ⟨k,big,par,b,h⟩ := ih (by omega)
      obtain ⟨m,gt,bound,e,step⟩ := advance nz k (survivesTo_mono (by omega) perm) big par
      have := step f cov
      rw [Nat.pow_succ,Nat.mul_comm (2^i) 2,Nat.mul_assoc]
      exact ⟨m,by omega,e,by omega,by omega⟩
  obtain ⟨k,big,par,b,h⟩ := iterGain r large
  have tail := partial_run cov (n-k) k (survivesTo_mono (by omega) perm) big par
  rw [Nat.add_sub_of_le (by omega : k ≤ n)] at tail
  omega

/-- Every actual finite arrival, with no eventual-survival premise. -/
theorem arrival {n H u j : Nat} (long : n ≤ H) (a : Arrives n H u j)
    (r : Nat) (scale : 2^r * (j+1939) ≤ n+17) :
    n+r ≤ 3*loadAt n H u + j+1926 := by
  obtain ⟨y,nz,size,s,meet⟩ := source_exists a
  let f := fun k => decide (Arrives n H u k)
  let g := fun k => if k<n then f k else true
  have mark : Marks y g := by
    intro k big par tick
    rw [size] at big par tick
    unfold g
    split
    · rename_i lt
      exact decide_eq_true (transfer_seed long nz size s meet (by omega) lt par tick)
    · rfl
  have eq (i : Nat) (le : i ≤ n) : occupied g i = occupied f i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [occupied,occupied,ih (by omega),show g i = f i by simp [g,show i<n by omega]]
  have ans := bound nz r n (survivesTo_mono (by omega) s) (by rw [size]; exact scale) g mark
  rw [size,eq n (by omega)] at ans
  exact ans

def threshold (B : Nat) := 2^(B+1927)*(B+1939)+B+1889
def Light (n H N d : Nat) := ∀ j u, First n H j u →
    (j%2=0 → 3*loadAt n H u ≤ n+d) ∧ (j%2=1 → 2*loadAt n H u + N ≤ n)

/-- One finite relaxed table certifies simultaneous exclusions across all endpoints. -/
theorem exclude {n H N d B : Nat} (big : threshold B ≤ N)
    (scale : 2^d*(N+1) ≤ n) (long : n ≤ H) (test : Light n H N d)
    {l v : Nat} (e : Entry n H l v) : B < l := by
  obtain ⟨j,u,a⟩ := first_exists (n := n) (H := H) ⟨l,v,e⟩
  have le := a.2.1 l v e
  obtain ⟨even,odd⟩ := test j u a
  apply Nat.lt_of_not_ge
  intro small
  unfold threshold at big
  by_cases par : j%2=1
  · have := odd_saturation long a.1.2.2 par
    specialize odd par
    omega
  specialize even (by omega)
  have room : 2^(d+(B+1927))*(j+1939) ≤ n+17 := by
    rw [Nat.pow_add,Nat.mul_assoc]
    have aux := Nat.mul_le_mul_left (2^(B+1927)) (show j+1939 ≤ B+1939 by omega)
    apply Nat.le_trans _ (Nat.le_trans scale (Nat.le_add_right n 17))
    exact Nat.mul_le_mul_left _ (by omega)
  have := arrival long a.1.2.2 _ room
  omega

/-- Explicitly convert one passing table into a full certificate at any
requested smaller meeting width. -/
theorem convert {n H N d m : Nat} (large : 56 ≤ m) (big : threshold (start m+3) ≤ N)
    (scale : 2^d*(N+1) ≤ n) (long : n ≤ H) (test : Light n H N d) :
    Clear m (n-m+H) := by
  have le : m ≤ n := by
    have aux := Nat.le_trans (Nat.le_mul_of_pos_left (N+1)
      (Nat.pow_pos (by decide : 0 < 2))) scale
    have mult := Nat.le_mul_of_pos_left (start m+3+1939)
      (Nat.pow_pos (n := start m+3+1927) (by decide : 0 < 2))
    unfold threshold start at *
    omega
  rintro u _ ⟨j,lt,a⟩ p hp
  obtain ⟨k,pr,b⟩ := near large (by omega) lt a hp
  refine ⟨k,pr,?_⟩
  intro r
  obtain ⟨arr,sz⟩ := move le pr.2.1 r
  have bad := exclude big scale long test (l := k) (v := iter F (n-m) u)
    ⟨Nat.lt_of_lt_of_le pr.2.1 le,sz,arr⟩
  omega
#print axioms arrival
#print axioms exclude
#print axioms convert
end FinitePressure

namespace FinitePressure
/-- No stabilization time is used to choose the size of the requested test. -/
theorem direct (tests : LightFirst) : MissingOrigins := by
  intro M
  let m := M+56
  obtain ⟨n,H,d,s,l,t⟩ := tests (threshold (start m+3))
  have le := Nat.le_trans (Nat.le_mul_of_pos_left (threshold (start m+3)+1)
    (Nat.pow_pos (by decide : 0 < 2))) s
  have mult := Nat.le_mul_of_pos_left (start m+3+1939)
    (Nat.pow_pos (n := start m+3+1927) (by decide : 0 < 2))
  refine ⟨m,n-m+H,by unfold m; omega,?_,convert (by unfold m; omega) (Nat.le_refl _) s l t⟩
  unfold threshold start at *
  omega
#print axioms direct
end FinitePressure
