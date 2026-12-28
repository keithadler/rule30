import MixedGrowth
import Ruliology.CellularAutomata.Rule30MaskedPacking
open GapBalance
namespace Weighted
open FactorGrowth
set_option maxHeartbeats 6000000
variable {f : Nat → Nat} {R n k : Nat}

/-- A maximal list of distinct right-special factors of length n, with
the prescribed suffix at position zero. -/
def Reps (f : Nat → Nat) (R n a k : Nat) (u : Nat → Nat) :=
  u 0=a ∧ (∀ i, i<k → Split f R (u i) n) ∧
  ∀ i j, i<j → j<k → ¬EqAt f (u i) (u j) n

theorem pile {a h u} (fam : Rich f R n h) (rep : Reps f R n a k u) :
    Rich f R (n+1) (h+k) := by
  obtain ⟨v,hv⟩ := fam
  have step (r : Nat) (le : r≤k) : ∃ w, Family f R (n+1) (h+r) w ∧
      (∀ i, i<h → w i=v i) ∧ ∀ i, i<r → EqAt f (w (h+i)) (u i) n := by
    induction r with
    | zero =>
      refine ⟨v,⟨hv.1,?_⟩,fun _ _ => rfl,by intros;omega⟩
      exact fun i j l hj e => hv.2 i j l hj (fun x hx => e x (by omega))
    | succ r ih =>
      obtain ⟨w,p,old,q⟩ := ih (by omega)
      obtain ⟨b,bl,be,bm⟩ := FactorGrowth.add hv (rep.2.1 r le)
      refine ⟨fun i => if i=h+r then b else w i,⟨?_,?_⟩,?_,?_⟩
      · intro i hi; dsimp; split
        · exact bl
        exact p.1 i (by omega)
      · intro i j lt hj e
        dsimp at e
        rw [ite_eq_right (by omega : i≠h+r)] at e
        split at e
        · by_cases l : i<h
          · rw [old i l] at e; exact bm i l e
          apply rep.2.2 (i-h) r (by omega) le
          have prev := q (i-h) (by omega)
          rw [Nat.add_sub_of_le (by omega : h≤i)] at prev
          exact fun x hx => (prev x hx).symm.trans ((e x (by omega)).trans (be x hx))
        exact p.2 i j lt (by omega) e
      · intro i hi; dsimp; rw [ite_eq_right (by omega : i≠h+r),old i hi]
      · intro i hi; dsimp; split
        · rw [show i=r by omega]; exact be
        exact q i (by omega)
  obtain ⟨w,p,_⟩ := step k (Nat.le_refl _)
  exact ⟨w,p⟩

theorem maximal {a h D : Nat} (s : Split f R a n) (fam : Rich f R n h)
    (lack : ¬Rich f R (n+1) (h+D+2)) :
    ∃ r u, r≤D ∧ Reps f R n a (r+1) u ∧
      ∀ i, Split f R i n → ∃ j, j≤r ∧ EqAt f i (u j) n := by
  suffices go : ∀ d r u, r+d=D+1 → Reps f R n a (r+1) u →
      ∃ l v, l≤D ∧ Reps f R n a (l+1) v ∧
        ∀ i, Split f R i n → ∃ j, j≤l ∧ EqAt f i (v j) n from
    go (D+1) 0 (fun _ => a) (by omega) ⟨rfl,fun _ _ => s,by intros;omega⟩
  intro d
  induction d with
  | zero =>
    intro r u h rep
    exact False.elim (lack (restrict (pile fam rep) (by omega)))
  | succ d ih =>
    intro r u hr rep
    by_cases ok : ∀ i, Split f R i n → ∃ j, j≤r ∧ EqAt f i (u j) n
    · exact ⟨r,u,by omega,rep,ok⟩
    apply Classical.byContradiction
    intro no
    apply ok
    intro i si
    apply Classical.byContradiction
    intro fail
    apply no
    refine ih (r+1) (fun j => if j=r+1 then i else u j) (by omega) ⟨?_,?_,?_⟩
    · simp [rep.1]
    · intro j hj; dsimp;split
      · exact si
      exact rep.2.1 _ (by omega)
    intro j l lt hl eq
    dsimp at eq
    rw [ite_eq_right (by omega : j≠r+1)] at eq
    split at eq
    · exact fail ⟨j,by omega,fun x hx => (eq x hx).symm⟩
    exact rep.2.2 j l lt (by omega) eq

def Table (f : Nat → Nat) (R J n d : Nat) :=
  ∃ len idx : Nat → Nat, ∀ l, l<n → ∀ i, Split f R i l →
    EqAt f i (J-l) l ∨ ∃ p, p<d ∧ len p=l ∧ EqAt f i (idx p) l

theorem table {J D : Nat} (chain : ∀ l, l<n → Split f R (J-l) l)
    (lack : ∀ l, l≤n → ¬Rich f R l (l+D+1)) :
    ∃ d, d≤D ∧ Rich f R n (n+1+d) ∧ Table f R J n d := by
  induction n with
  | zero =>
    exact ⟨0,Nat.zero_le _,⟨fun _ => 0, fun _ _ => Nat.zero_le _,by intros;omega⟩,
      fun _ => 0,fun _ => 0,by intros;omega⟩
  | succ n ih =>
    obtain ⟨d,le,fam,len,idx,ok⟩ := ih (fun i hi => chain i (by omega)) (fun i hi => lack i (by omega))
    obtain ⟨r,u,hr,rep,cover⟩ := maximal (D:=D-d) (chain n (by omega)) fam
      (fun e => lack (n+1) (by omega) (restrict e (by omega)))
    refine ⟨d+r,by omega,restrict (pile fam rep) (by omega),
      fun p => if p<d then len p else n,fun p => if p<d then idx p else u (p-d+1),?_⟩
    intro l hl i s
    by_cases h : l=n
    · subst l
      obtain ⟨j,hj,e⟩ := cover i s
      by_cases zero : j=0
      · rw [zero,rep.1] at e; exact .inl e
      right
      refine ⟨d+j-1,by omega,ite_eq_right (by omega),?_⟩
      dsimp;rw [ite_eq_right (by omega : ¬d+j-1<d),show d+j-1-d+1=j by omega];exact e
    rcases ok l (by omega) i s with a|⟨p,hp,e,g⟩
    · exact .inl a
    exact .inr ⟨p,by omega,by simpa [hp] using e,by simpa [hp] using g⟩
end Weighted
