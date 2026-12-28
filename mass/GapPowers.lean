import GapSpatial
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Adjacent MassFrontier
namespace MixedClock
abbrev Word := List Bool

def Begins (x w : Word) := ∃ u, w=x++u
def Seen (y t : Nat) (w : Word) := trace (iter F t y) w.length=w

theorem subword {y t : Nat} {x w : Word} (h : Seen y t w) (a : Begins x w) :
    Seen y t x := by
  obtain ⟨u,rfl⟩ := a
  unfold Seen at *
  rw [List.length_append,trace_add] at h
  exact List.append_inj_left h (trace_length _ _)

theorem overlap {y t : Nat} (nz : y≠0) {p d : Word}
    (pos : 0<p.length) (first : Begins d p) (h : Seen y t (p++p++d)) :
    d.length≤y.log2+t := by
  obtain ⟨i,hi,ne⟩ := distinguish nz (show t<t+p.length by omega)
  apply Classical.byContradiction
  intro bad
  have e : Seen y t (p++d) := by
    apply subword h
    obtain ⟨u,eq⟩ := first
    exact ⟨u++d,by rw [eq]; simp [List.append_assoc]⟩
  have f : Seen y (t+p.length) (p++d) := by
    unfold Seen at *
    rw [List.append_assoc,List.length_append,trace_add] at h
    rw [iter_F_add]
    exact List.append_inj_right h (trace_length _ _)
  have lt : i<(p++d).length := by rw [List.length_append]; omega
  have same := congrArg (fun w : Word => w[i]?) (e.trans f.symm)
  rw [List.getElem?_eq_getElem (by rw [trace_length]; exact lt),
      List.getElem?_eq_getElem (by rw [trace_length]; exact lt),
      trace_getElem _ _ _ lt,trace_getElem _ _ _ lt] at same
  exact ne ((reading _ _ _).symm.trans ((Option.some.inj same).trans (reading _ _ _)))

/-- Either append the older block to the newer one, or start with
two copies of the newer block followed by the older prefix. -/
def Build (w : Nat → Word) := 0<(w 0).length ∧ 0<(w 1).length ∧
  ∀ n, w (n+2)=w (n+1)++w n ∨ Begins (w (n+1)++w (n+1)++w n) (w (n+2))

theorem longer {w : Nat → Word} (g : Build w) (n : Nat) :
    (w (n+1)).length+(w n).length≤(w (n+2)).length ∧ Begins (w (n+1)) (w (n+2)) := by
  rcases g.2.2 n with e|⟨u,e⟩
  · rw [e,List.length_append]; exact ⟨Nat.le_refl _,_,rfl⟩
  rw [e]
  exact ⟨by simp only [List.length_append]; omega,w (n+1)++(w n++u),by simp only [List.append_assoc]⟩

theorem growth {w : Nat → Word} (g : Build w) (n : Nat) :
    n+1≤(w (n+1)).length := by
  induction n with
  | zero => exact g.2.1
  | succ n ih =>
    change n+2≤(w (n+2)).length
    have e := (longer g n).1
    have p : 0<(w n).length := by
      cases n with
      | zero => exact g.1
      | succ j =>
        have p (a : Nat) : 0<(w (a+1)).length := by
          induction a with
          | zero => exact g.2.1
          | succ a prev => change 0<(w (a+2)).length; have := (longer g a).1; omega
        exact p j
    omega

theorem earlier {w : Nat → Word} (g : Build w) {y t : Nat} (n : Nat)
    (h : Seen y t (w (n+2))) : Seen y t (w (n+1)) :=
  subword h (longer g n).2

theorem short_step {w : Nat → Word} (g : Build w) {y t : Nat} (nz : y≠0)
    (n : Nat) (big : y.log2+t<(w (n+1)).length)
    (h : Seen y t (w (n+3))) : w (n+3)=w (n+2)++w (n+1) := by
  rcases g.2.2 (n+1) with e|e
  · exact e
  have l := (longer g n).1
  exact False.elim (Nat.not_le_of_gt big
    (overlap nz (by omega) (longer g n).2 (subword h e)))

/-- Four successive concatenations produce a repeated block with
an extra prefix. Any longer step already forces that obstruction. -/
theorem power_bound {y t : Nat} (nz : y≠0) {w : Nat → Word} (g : Build w)
    (n : Nat) (h : Seen y t (w (n+6))) : (w (n+1)).length≤y.log2+t := by
  apply Classical.byContradiction
  intro bad
  have h5 := earlier g (n+4) h
  have h4 := earlier g (n+3) h5
  have h3 := earlier g (n+2) h4
  have l2 := (longer g n).1
  have l3 := (longer g (n+1)).1
  have l4 := (longer g (n+2)).1
  change (w (n+2)).length+(w (n+1)).length≤(w (n+3)).length at l3
  change (w (n+3)).length+(w (n+2)).length≤(w (n+4)).length at l4
  have e3 := short_step g nz n (by omega) h3
  have e4 : w (n+4)=w (n+3)++w (n+2) := short_step g nz (n+1)
    (show y.log2+t<(w (n+2)).length by omega) h4
  have e5 : w (n+5)=w (n+4)++w (n+3) := short_step g nz (n+2)
    (show y.log2+t<(w (n+3)).length by omega) h5
  have e6 : w (n+6)=w (n+5)++w (n+4) := short_step g nz (n+3)
    (show y.log2+t<(w (n+4)).length by omega) h
  have pre : Begins (w (n+1)) (w (n+4)) := by
    obtain ⟨u,hu⟩ := (longer g n).2
    rw [e4,e3,hu]
    exact ⟨u++(w (n+1)++(w (n+1)++u)),by simp [List.append_assoc]⟩
  apply bad
  apply overlap nz (by omega) pre
  apply subword h
  exact ⟨w (n+2),by rw [e6,e5,e4,e3]; simp only [List.append_assoc]⟩

theorem power_deadline {y : Nat} (nz : y≠0) (t : Nat) {w : Nat → Word} (g : Build w) :
    ¬Seen y t (w (y.log2+t+6)) := by
  intro h
  have := power_bound nz g (y.log2+t) h
  have := growth g (y.log2+t)
  omega
#print axioms power_deadline
end MixedClock
