import DirectedTriple
open Ruliology.CellularAutomata Rule30ZeroBoundary Rule30ZeroBoundary.IntegerForm
open Rule30ZeroCoastBridge Adjacent MassFrontier
namespace MixedClock

/-- Two different start times have different observed words by the later
row's top bit. This is the official Jen clock in comparison form. -/
theorem distinguish {y a b : Nat} (nz : y≠0) (lt : a<b) :
    ∃ i, i≤y.log2+b ∧ readBit y (a+i) ≠ readBit y (b+i) := by
  have edge : rowOfNat y (y.log2+1) = true := Nat.testBit_log2 nz
  have high : ∀ k, y.log2+1 < k → rowOfNat y k = false := by
    rintro (_|k) h
    · omega
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le Nat.lt_log2_self
        (Nat.pow_le_pow_right (by decide) (by omega : y.log2+1 ≤ k)))
  apply Classical.byContradiction
  intro none
  have h := jen_clock (by omega) edge high (T:=a) (ℓ:=y.log2+b+(b-a)) (P:=b-a) (by omega)
  suffices f : ∀ t, a≤t → t+(b-a)≤a+(y.log2+b+(b-a)) →
      zrow (rowOfNat y) (t+(b-a)) 1 = zrow (rowOfNat y) t 1 by
    have := h f
    omega
  intro t lo hi
  simp only [zrow_rowOfNat_col1]
  apply Eq.symm
  apply Classical.byContradiction
  intro ne
  exact none ⟨t-a,by omega,by rw [show a+(t-a)=t by omega,
    show b+(t-a)=t+(b-a) by omega]; exact ne⟩

def atGap (y t : Nat) : Nat → Nat
  | 0 => t
  | n+1 => advance y (atGap y t n)

theorem sizeGap (y t : Nat) : gap y t=6 ∨ gap y t=10 := by
  unfold gap; split <;> simp

theorem span (y t n : Nat) : t+6*n≤atGap y t n ∧ atGap y t n≤t+10*n := by
  induction n with
  | zero => simp [atGap]
  | succ n ih =>
    rw [atGap,advance]
    have := sizeGap y (atGap y t n)
    omega

theorem joinGap (y t m n : Nat) :
    atGap y t (m+n) = atGap y (atGap y t m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc,atGap,ih]; rfl

theorem zeroAt {y t : Nat} (z : readBit y t=false) (n : Nat)
    (live : SurvivesTo y (atGap y t n+11)) : readBit y (atGap y t n)=false := by
  induction n with
  | zero => exact z
  | succ n ih =>
    rw [atGap,advance] at live ⊢
    have s := survivesTo_mono (show atGap y t n+11≤_ by omega) live
    exact reset s (ih s)

def Same (y a b n : Nat) := ∀ j, j<n → gap y (atGap y a j) = gap y (atGap y b j)

theorem offset {y a b n : Nat} (e : Same y a b n) :
    atGap y a n + b = atGap y b n + a := by
  induction n with
  | zero => simp [atGap,Nat.add_comm]
  | succ n ih =>
    have := ih (fun j hj => e j (by omega))
    rw [atGap,atGap,advance,advance,e n (by omega)]
    omega

theorem splitGap {y a b : Nat} (nz : y≠0) (lt : a<b)
    (za : readBit y a=false) (zb : readBit y b=false)
    (live : SurvivesTo y (y.log2+2*b+11)) :
    ∃ n, Same y a b n ∧ atGap y b n≤y.log2+2*b ∧
      gap y (atGap y a n) ≠ gap y (atGap y b n) := by
  obtain ⟨i,hi,ne⟩ := distinguish nz lt
  suffices go : ∀ d n, Same y a b n → atGap y b n + d = b+i →
      ∃ m, Same y a b m ∧ atGap y b m≤y.log2+2*b ∧
        gap y (atGap y a m) ≠ gap y (atGap y b m) from
    go i 0 (by intro j h; omega) rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro n e eq
    have o := offset e
    by_cases f : gap y (atGap y a n)=gap y (atGap y b n)
    · by_cases small : d≤gap y (atGap y b n)
      · have la := survivesTo_mono (show atGap y a n+11≤_ by omega) live
        have lb := survivesTo_mono (show atGap y b n+11≤_ by omega) live
        have u := gap_spec la (zeroAt za n la) d (by omega)
        have v := gap_spec lb (zeroAt zb n lb) d small
        rw [f,show atGap y a n+d=a+i by omega] at u
        rw [eq] at v
        exact False.elim (ne (u.trans v.symm))
      have := sizeGap y (atGap y b n)
      refine ih (d-gap y (atGap y b n)) (by omega) (n+1) ?_ ?_
      · intro j hj
        by_cases h : j=n
        · subst j; exact f
        exact e j (by omega)
      rw [atGap,advance]
      omega
    exact ⟨n,e,by omega,f⟩
end MixedClock
