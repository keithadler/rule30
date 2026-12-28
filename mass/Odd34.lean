import LeaderLoad
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Adjacent MassFrontier FiniteTransfer
namespace Odd34

def residue := 283083094

def Narrow (k : Nat) : Prop := ∃ x, SwitchParent x k k ∧
  x % 2^34 = residue ∧ Immortal (x+2^k)

private theorem paths {d : Nat} (h : d=34 ∨ d=38 ∨ d=40) :
    ∃ b, Blocks b ∧ (past b).length = d ∧
      (past b).take 34 = trace residue 34 := by
  rcases h with rfl|rfl|rfl
  · exact ⟨_,.six (.six (.six .empty)),rfl,by decide +kernel⟩
  · exact ⟨_,.six (.six (.ten .empty)),rfl,by decide +kernel⟩
  · exact ⟨_,.six (.six (.six (.six .empty))),rfl,by decide +kernel⟩

private theorem make {y t k d : Nat} (nz : y ≠ 0) (late : 1921 ≤ t)
    (life : Immortal (iter F t y)) (h : d=34 ∨ d=38 ∨ d=40)
    (eq : y.log2+t=k+d) (big : 34 ≤ k) (odd : k%2=1) : Narrow k := by
  obtain ⟨b,blocks,len,init⟩ := paths h
  obtain ⟨z,c,_,tr⟩ := prepend nz late life b blocks d len (by omega)
  rw [show y.log2+t-d=k by omega] at c
  have bit := odd_read (h := k-6) (by omega) (c.2.2.2.2 _)
  obtain ⟨x,p,s,rfl⟩ := parent_of_bit (by omega) c bit
  refine ⟨x,p,?_,s⟩
  have te := trace_take (x+2^k) 34 d (by omega)
  rw [tr,init] at te
  have low := (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mp te.symm
  rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 big),
    (add_two_pow_mod_and_bits p.2.1).2.1] at low
  exact low

theorem pair {y : Nat} (s : Immortal y) (par : y.log2%2=1)
    (k : Nat) (big : y.log2+1887 ≤ k) (odd : k%2=1) :
    Narrow k ∨ Narrow (k+2) := by
  let r := (k+34-y.log2)/2
  obtain ⟨i,hi,z,_⟩ := survivesTo_exists_reset_in_five_even_steps y r 1 (by decide) (s _)
  let t := 2*(r+i)
  have e : y.log2+t=k+34+2*i := by unfold t r; omega
  have live : Immortal (iter F t y) :=
    fun H => (survivesTo_shift_at_even_zero y (r+i) H (s _) z).1
  by_cases alt : i=1 ∨ i=4
  · right
    exact make (d := 32+2*i) (nonzero s) (by omega) live (by omega) (by omega) (by omega) (by omega)
  · left
    exact make (d := 34+2*i) (nonzero s) (by omega) live (by omega) (by omega) (by omega) odd

def Excluded := ∀ y : Nat, y.log2%2=1 → ¬ Immortal y
def Dry (k H : Nat) := ∀ x, SwitchParent x k k → x % 2^34 = residue →
  ¬ SurvivesTo (x+2^k) H

theorem criterion : Excluded ↔ ∀ N, ∃ k H, N ≤ k ∧ k%2=1 ∧ Dry k H ∧ Dry (k+2) H := by
  constructor
  · intro ex N
    let k := 2*N+1
    obtain ⟨H,st⟩ := stabilize (2^(k+3))
    have dry (l : Nat) (le : l≤k+2) (odd : l%2=1) : Dry l H := by
      intro x p _ s
      have h := (add_two_pow_mod_and_bits p.2.1).1
      have live := st (x+2^l) (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))) s
      have top := (Nat.log2_eq_iff (nonzero live)).mpr (And.intro (by omega : 2^l ≤ x+2^l) h)
      exact ex _ (by rw [top]; exact odd) live
    exact ⟨k,H,by unfold k; omega,by unfold k; omega,dry k (by omega) (by unfold k; omega),
      dry (k+2) (by omega) (by unfold k; omega)⟩
  · intro gaps y odd s
    obtain ⟨k,H,b,p,a,c⟩ := gaps (y.log2+1887)
    rcases pair s odd k b p with ⟨x,w,h,v⟩|⟨x,w,h,v⟩
    · exact a x w h (v H)
    · exact c x w h (v H)

#print axioms pair
#print axioms criterion
end Odd34

namespace Odd34
private theorem next {y : Nat} (s : Immortal y) :
    readBit y 6 = false ∨ readBit y 10 = false := by
  have law : ∀ a b c d e f g h i j k : Bool,
      accept [a,b,c,d,e,f,g,h,i,j,k] = true → g = false ∨ k = false := by decide +kernel
  exact law (readBit y 0) (readBit y 1) (readBit y 2) (readBit y 3) (readBit y 4)
    (readBit y 5) (readBit y 6) (readBit y 7) (readBit y 8) (readBit y 9) (readBit y 10) (s 11)

theorem three_of_five {y : Nat} (s : Immortal y) (par : y.log2%2=1)
    (k : Nat) (big : y.log2+1887 ≤ k) (odd : k%2=1) :
    ∃ a b c : Nat, a < b ∧ b < c ∧ c < 5 ∧
      Narrow (k+2*a) ∧ Narrow (k+2*b) ∧ Narrow (k+2*c) := by
  let r := (k+34-y.log2)/2
  obtain ⟨i,hi,z,_⟩ := survivesTo_exists_reset_in_five_even_steps y r 1 (by decide) (s _)
  let t := 2*(r+i)
  have e : y.log2+t=k+34+2*i := by unfold t r; omega
  have live : Immortal (iter F t y) :=
    fun H => (survivesTo_shift_at_even_zero y (r+i) H (s _) z).1
  obtain ⟨g,hg,w⟩ : ∃ g : Nat, (g=3 ∨ g=5) ∧ readBit (iter F t y) (2*g) = false := by
    rcases next live with a|a
    · exact ⟨3,by omega,a⟩
    · exact ⟨5,by omega,a⟩
  have later : Immortal (iter F (t+2*g) y) := by
    rw [iter_F_add]
    exact fun H => (survivesTo_shift_at_even_zero _ g H (live _) w).1
  have hit (a : Nat) (h : i=a ∨ i=a+2 ∨ i=a+3 ∨ i+g=a ∨ i+g=a+2 ∨ i+g=a+3) :
      Narrow (k+2*a) := by
    by_cases f : i=a ∨ i=a+2 ∨ i=a+3
    · exact make (d := 34+2*i-2*a) (nonzero s) (by omega) live (by omega) (by omega) (by omega) (by omega)
    · exact make (d := 34+2*(i+g)-2*a) (nonzero s) (by omega) later (by omega) (by omega) (by omega) (by omega)
  have comb : ∃ a b c : Nat, a<b ∧ b<c ∧ c<5 ∧
      ∀ x, x=a ∨ x=b ∨ x=c → i=x ∨ i=x+2 ∨ i=x+3 ∨ i+g=x ∨ i+g=x+2 ∨ i+g=x+3 := by
    have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> rcases hg with rfl|rfl
    · exact ⟨0,1,3,by decide,by decide,by decide,by intro x; omega⟩
    · exact ⟨0,2,3,by decide,by decide,by decide,by intro x; omega⟩
    · exact ⟨1,2,4,by decide,by decide,by decide,by intro x; omega⟩
    · exact ⟨1,3,4,by decide,by decide,by decide,by intro x; omega⟩
    · exact ⟨0,2,3,by decide,by decide,by decide,by intro x; omega⟩
    · exact ⟨0,2,4,by decide,by decide,by decide,by intro x; omega⟩
    · exact ⟨0,1,3,by decide,by decide,by decide,by intro x; omega⟩
    · exact ⟨0,1,3,by decide,by decide,by decide,by intro x; omega⟩
    · exact ⟨1,2,4,by decide,by decide,by decide,by intro x; omega⟩
    · exact ⟨1,2,4,by decide,by decide,by decide,by intro x; omega⟩
  obtain ⟨a,b,c,x,y',z',all⟩ := comb
  exact ⟨a,b,c,x,y',z',hit a (all _ (by simp)),hit b (all _ (by simp)),hit c (all _ (by simp))⟩
#print axioms three_of_five
end Odd34
