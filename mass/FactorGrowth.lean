import BranchSpacing

/-! Counting factors using a common range of start positions. -/
open GapBalance
namespace FactorGrowth
set_option maxHeartbeats 4000000

def Family (f : Nat → Nat) (R n k : Nat) (u : Nat → Nat) :=
  (∀ i, i<k → u i≤R) ∧
  ∀ i j, i<j → j<k → ¬EqAt f (u i) (u j) n

def Rich (f : Nat → Nat) (R n k : Nat) := ∃ u, Family f R n k u

/-- A factor at i with two different following symbols. -/
def Split (f : Nat → Nat) (R i n : Nat) :=
  i≤R ∧ ∃ j, j≤R ∧ EqAt f i j n ∧ f (i+n)≠f (j+n)

def Double (f : Nat → Nat) (R n : Nat) :=
  ∃ i j, Split f R i n ∧ Split f R j n ∧ ¬EqAt f i j n

variable {f u : Nat → Nat} {R n k i j : Nat}

theorem restrict (h : Rich f R n k) {m : Nat} (le : m≤k) : Rich f R n m := by
  obtain ⟨v,l,d⟩ := h
  exact ⟨v,fun i hi => l i (by omega),fun i j lt hj => d i j lt (by omega)⟩

theorem collision (lack : ¬Rich f R n (k+1)) (room : k≤R) :
    ∃ i j, i<j ∧ j≤k ∧ EqAt f i j n := by
  apply Classical.byContradiction
  intro h
  exact lack ⟨id,fun i hi => by change i≤R;omega,
    fun i j lt hj e => h ⟨i,j,lt,by omega,e⟩⟩

theorem add (h : Family f R n k u) (s : Split f R i n) :
    ∃ a, a≤R ∧ EqAt f a i n ∧ ∀ p, p<k → ¬EqAt f (u p) a (n+1) := by
  obtain ⟨l,j,r,same,diff⟩ := s
  by_cases m : ∃ p, p<k ∧ EqAt f (u p) i (n+1)
  · obtain ⟨p,hp,e⟩ := m
    refine ⟨j,r,fun a ha => (same a ha).symm,?_⟩
    intro q hq g
    have eq : EqAt f (u p) (u q) n :=
      fun a ha => (e a (by omega)).trans ((same a ha).trans (g a (by omega)).symm)
    rcases Nat.lt_trichotomy p q with lt|rfl|gt
    · exact h.2 _ _ lt hq eq
    · exact diff ((e n (by omega)).symm.trans (g n (by omega)))
    exact h.2 _ _ gt hp (fun a ha => (eq a ha).symm)
  exact ⟨i,l,fun _ _ => rfl,fun p hp e => m ⟨p,hp,e⟩⟩

theorem grow (h : Rich f R n k) (s : Split f R i n) : Rich f R (n+1) (k+1) := by
  obtain ⟨v,x⟩ := h
  obtain ⟨a,l,_,miss⟩ := add x s
  refine ⟨fun p => if p=k then a else v p,?_,?_⟩
  · intro p hp;dsimp only;split
    · exact l
    exact x.1 _ (by omega)
  intro p q lt hq e; dsimp only at e
  rw [ite_eq_right (by omega : p≠k)] at e
  split at e
  · exact miss _ (by omega) e
  exact x.2 _ _ lt (by omega) (fun t ht => e t (by omega))

theorem grow_two (h : Rich f R n k) (d : Double f R n) : Rich f R (n+1) (k+2) := by
  obtain ⟨v,x⟩ := h
  obtain ⟨i,j,s,t,ne⟩ := d
  obtain ⟨a,l,e,miss⟩ := add x s
  obtain ⟨b,r,g,other⟩ := add x t
  refine ⟨fun p => if p=k then a else if p=k+1 then b else v p,?_,?_⟩
  · intro p hp;dsimp only;split
    · exact l
    split
    · exact r
    exact x.1 _ (by omega)
  intro p q lt hq same; dsimp only at same
  by_cases h : p=k
  · rw [ite_eq_left h,ite_eq_right (by omega : q≠k),ite_eq_left (by omega : q=k+1)] at same
    exact ne (fun z hz => (e z hz).symm.trans ((same z (by omega)).trans (g z hz)))
  rw [ite_eq_right h,ite_eq_right (by omega : p≠k+1)] at same
  split at same
  · exact miss _ (by omega) same
  split at same
  · exact other _ (by omega) same
  exact x.2 _ _ lt (by omega) (fun z hz => same z (by omega))
end FactorGrowth
