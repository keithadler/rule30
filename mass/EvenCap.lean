import Predictions
open Ruliology.CellularAutomata
open Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge Adjacent
namespace MassFrontier

private theorem next_zero {z : Nat} (s : SurvivesTo z 11) :
    readBit z 6 = false ∨ readBit z 10 = false := by
  have law : ∀ a b c d e f g h i j k : Bool,
      accept [a,b,c,d,e,f,g,h,i,j,k] = true → g = false ∨ k = false := by decide +kernel
  exact law (readBit z 0) (readBit z 1) (readBit z 2) (readBit z 3) (readBit z 4)
    (readBit z 5) (readBit z 6) (readBit z 7) (readBit z 8) (readBit z 9) (readBit z 10) s

/-- Every five samples spaced four ticks apart starting on an even
tick include a reset. The two legal reset gaps both equal 2 modulo 4. -/
theorem reset_in_five {z j : Nat} (even : j%2=0) (s : SurvivesTo z (j+19)) :
    ∃ i, i<5 ∧ readBit z (j+4*i) = false := by
  obtain ⟨d,hd,a,b,_⟩ := survivesTo_exists_reset_in_five_even_steps z (j/2) 11
    (by decide) (by rw [show 2*(j/2)+8+11=j+19 by omega]; exact s)
  by_cases h : d%2=0
  · refine ⟨d/2,by omega,?_⟩
    rw [show j+4*(d/2)=2*(j/2+d) by omega]
    exact a
  rcases next_zero b with e|e
  · refine ⟨(d+3)/2,by omega,?_⟩
    rw [show j+4*((d+3)/2)=2*(j/2+d)+6 by omega]
    unfold readBit
    rw [iter_F_add]; exact e
  · refine ⟨(d+5)/2,by omega,?_⟩
    rw [show j+4*((d+5)/2)=2*(j/2+d)+10 by omega]
    unfold readBit
    rw [iter_F_add]; exact e

/-- Once the six-back test lies on the shared future at every width
under consideration, a run of five even origins is impossible. -/
theorem no_five_even {n H u k : Nat} (long : n ≤ H) (late : n+48 ≤ 2*k)
    (endlt : k+8<n) (even : k%2=0) :
    ¬ ∀ i, i<5 → Arrives n H u (k+2*i) := by
  intro all
  have first : Arrives n H u k := all 0 (by decide)
  obtain ⟨x,_,_,_,_,_,_,_,s,e⟩ := first
  obtain ⟨i,hi,z⟩ := reset_in_five (j := k-6) (by omega)
    (survivesTo_mono (by omega) s)
  have bit := arrival_bit (by omega : n+48 ≤ 2*(k+2*i)) (by omega)
    (by omega) (all i hi)
  rw [← e] at bit
  unfold readBit at bit
  rw [← iter_F_add,show n+42-k+(2*(k+2*i)-n-48)=k-6+4*i by omega] at bit
  unfold readBit at z
  rw [z] at bit
  contradiction

private theorem two_count {f : Nat → Bool} (k : Nat) (off : f (k+1) = false) :
    occupied f (k+2) = occupied f k + (f k).toNat := by
  rw [occupied,off,occupied]; rfl

private theorem ten_count {f : Nat → Bool} (k : Nat)
    (off : ∀ i, i<5 → f (k+2*i+1) = false)
    (miss : ¬ ∀ i, i<5 → f (k+2*i) = true) :
    occupied f (k+10) ≤ occupied f k + 4 := by
  have law : ∀ a b c d e : Bool,
      (¬ (a=true ∧ b=true ∧ c=true ∧ d=true ∧ e=true)) →
      a.toNat+b.toNat+c.toNat+d.toNat+e.toNat ≤ 4 := by decide
  have h := law (f k) (f (k+2)) (f (k+4)) (f (k+6)) (f (k+8)) (by
    rintro ⟨a,b,c,d,e⟩
    apply miss
    intro i hi
    have cases5 : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases cases5 with rfl|rfl|rfl|rfl|rfl <;> assumption)
  have p := two_count (f := f) k (off 0 (by decide))
  have q := two_count (f := f) (k+2) (off 1 (by decide))
  have r := two_count (f := f) (k+4) (off 2 (by decide))
  have s := two_count (f := f) (k+6) (off 3 (by decide))
  have t := two_count (f := f) (k+8) (off 4 (by decide))
  simp only [Nat.add_assoc, Nat.reduceAdd] at p q r s t
  omega

/-- A block of length d starting on the even lane contributes at most
four hits per ten widths, with a bounded remainder. -/
private theorem tail_count {n H u : Nat} (large : n ≤ H)
    (off : ∀ k, k<n → k%2=1 → ¬Arrives n H u k)
    (d k : Nat) (late : n+48 ≤ 2*k) (par : k%2=0) (lt : k+d ≤ n) :
    let f := fun i => decide (Arrives n H u i)
    10*occupied f (k+d) ≤ 10*occupied f k + 4*d + 14 := by
  let f := fun i => decide (Arrives n H u i)
  induction d using Nat.strongRecOn generalizing k with
  | ind d ih =>
    have skipOdd (j : Nat) (hi : k+2*j+1<n) : f (k+2*j+1) = false :=
      decide_eq_false (off _ hi (by omega))
    by_cases sm : d < 10
    · have aux (m : Nat) (le : m ≤ d) :
          2*occupied f (k+m) ≤ 2*occupied f k + m + 1 := by
        induction m using Nat.strongRecOn with
        | ind m prev =>
          match m with
          | 0 => simp
          | 1 => rw [occupied]; cases f k <;> simp <;> omega
          | m+2 =>
            have p := prev m (by omega) (by omega)
            rw [show k+(m+2)=k+m+1+1 by omega,occupied,occupied]
            by_cases even : m%2=0
            · rw [show f (k+m+1)=false from decide_eq_false (off _ (by omega) (by omega))]
              cases f (k+m) <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega
            · rw [show f (k+m)=false from decide_eq_false (off _ (by omega) (by omega))]
              cases f (k+m+1) <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega
      have p := aux d (by omega)
      change 10*occupied f (k+d) ≤ 10*occupied f k + 4*d + 14
      omega
    · have p := ten_count (f := f) k (fun i hi => skipOdd i (by omega)) (by
        intro a
        apply no_five_even (u := u) large late (by omega) par
        exact fun i hi => of_decide_eq_true (a i hi))
      have q := ih (d-10) (by omega) (k+10) (by omega) (by omega) (by omega)
      rw [show k+10+(d-10)=k+d by omega] at q
      change 10*occupied f (k+d) ≤ 10*occupied f (k+10) + 4*(d-10) + 14 at q
      change 10*occupied f (k+d) ≤ 10*occupied f k + 4*d + 14
      omega

def Lane (n H u p : Nat) := ∃ k, k<n ∧ Arrives n H u k ∧ k%2=p

/-- Charge at most one in two below the shared six-back tests and
four in ten above them. The first b widths are assumed empty. -/
theorem even_cap {n H u b : Nat} (large : 52 ≤ n) (long : n ≤ H)
    (lane : Lane n H u 0) (low : 2*b ≤ n+48)
    (empty : ∀ k, k < b → ¬ Arrives n H u k) :
    20*loadAt n H u + 10*b ≤ 9*n + 89 := by
  let k := 2*((n+51)/4)
  have range : n+48 ≤ 2*k ∧ 2*k ≤ n+51 ∧ k%2=0 := by unfold k; omega
  obtain ⟨i,hi,arr,par⟩ := lane
  have off (j : Nat) (hj : j<n) (odd : j%2=1) (a : Arrives n H u j) : False := by
    have e := meeting_parity (by omega) hi hj arr a
    omega
  have prev := load_prefix_cap (n := n) (m := k) (by omega : 10 ≤ H)
    (by omega) (by omega) empty
  have last := tail_count long off (n-k) k range.1 range.2.2 (by omega)
  dsimp only at last
  rw [Nat.add_sub_of_le (by omega : k ≤ n)] at last
  unfold loadAt
  omega

theorem even_uniform {n H u : Nat} (large : 200 ≤ n) (long : n ≤ H)
    (lane : Lane n H u 0) :
    20*loadAt n H u + 1151 ≤ 9*n := by
  have clear (k : Nat) (hk : k < 124) : ¬Arrives n H u k := by
    rintro ⟨x,lt,big,a,b,l,p,d,s,_⟩
    have test := (eligible_iff (by omega) lt (Nat.le_refl k) p d).mpr
      ⟨survivesTo_mono (by omega) s,Or.inr (survivesTo_mono (by omega) s)⟩
    exact Cut124.first_124 k (by omega) x lt
      ⟨big,lt,a,b,l,by omega,p,d,test⟩ (survivesTo_mono (by omega) s)
  have := even_cap (by omega) long lane (by omega : 2*124 ≤ n+48) clear
  omega

/-- Any even group over the target must have an origin in the
first 7/30 of the range, up to nine widths of rounding allowance. -/
theorem early_excess {n H u : Nat} (large : 52 ≤ n) (long : n ≤ H)
    (lane : Lane n H u 0) (excess : n < 3*loadAt n H u) :
    ∃ k, 30*k < 7*n+267 ∧ Arrives n H u k := by
  let b := (7*n+296)/30
  have lim : 2*b ≤ n+48 ∧ 7*n+267 ≤ 30*b ∧ 30*b < 7*n+297 := by unfold b; omega
  apply Classical.byContradiction
  intro none
  have cap := even_cap large long lane lim.1 (fun j hj a => none ⟨j,by omega,a⟩)
  omega

theorem even_through_496 {n H u : Nat} (large : 200 ≤ n) (small : n ≤ 496)
    (long : n ≤ H) (lane : Lane n H u 0) : 3*loadAt n H u ≤ n := by
  have := even_uniform large long lane
  omega

#print axioms even_through_496
#print axioms even_cap
#print axioms even_uniform
#print axioms early_excess
end MassFrontier
