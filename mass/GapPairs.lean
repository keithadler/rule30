import MixedClock
import Pressure

open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Adjacent
namespace MixedClock

def gap (y t : Nat) := if readBit y (t+6) then 10 else 6

theorem gap_spec {y t : Nat} (live : SurvivesTo y (t+11)) (z : readBit y t = false) :
    ∀ i, i ≤ gap y t → readBit y (t+i) = decide (0<i ∧ i<gap y t) := by
  have even : t%2=0 := by
    by_cases e : t%2=0
    · exact e
    have bad := odd_read (h := t) (by omega) (survivesTo_mono (by omega) live)
    rw [z] at bad
    contradiction
  have ok := survivesTo_shift_at_even_zero y (t/2) 11 (survivesTo_mono (by omega) live)
  rw [show 2*(t/2)=t by omega] at ok
  have check : (acceptedWords 11).all (fun w =>
    let g := if w[6]? = some true then 10 else 6
    (List.range (g+1)).all fun i => w[i]? == some (decide (0<i ∧ i<g))) = true := by decide +kernel
  have law := List.all_eq_true.mp check _ ((mem_acceptedWords_iff _ _).mpr
    ⟨trace_length _ _,(ok z).1⟩)
  simp only [List.getElem?_eq_getElem (by rw [trace_length]; decide :
      6 < (trace (iter F t y) 11).length),trace_getElem _ _ _ (by decide : 6<11),
      ← iter_F_add, Option.some.injEq] at law
  intro i hi
  have small : i<11 := by unfold gap at hi; split at hi <;> omega
  have a := List.all_eq_true.mp law i (List.mem_range.mpr (Nat.lt_succ_of_le hi))
  rw [beq_iff_eq,List.getElem?_eq_getElem (by rw [trace_length]; exact small),
    trace_getElem _ _ _ small,← iter_F_add,Option.some.injEq] at a
  exact a

theorem reset {y t : Nat} (live : SurvivesTo y (t+11)) (z : readBit y t = false) :
    readBit y (t+gap y t) = false := by
  rw [gap_spec live z _ (Nat.le_refl _)]
  simp

def period (alt : Bool) (g : Nat) := if alt then 16 else g

theorem propagate {y t n : Nat} (live : SurvivesTo y (t+n+11)) (z : readBit y t = false)
    (alt : Bool) (law : ∀ j, t≤j → j<t+n → readBit y j = false →
      gap y (j+gap y j) = if alt then 16-gap y j else gap y j) :
    ∀ i, i<n → readBit y (t+i) = cycle (gap y t) (i%period alt (gap y t)) := by
  intro i
  induction i using Nat.strongRecOn generalizing t n with
  | ind i ih =>
    intro hi
    let g := gap y t
    let p := period alt g
    have gs : g=6 ∨ g=10 := by unfold g gap; split <;> simp
    have cur : SurvivesTo y (t+11) := survivesTo_mono (by omega) live
    have a := law t (by omega) (by omega) z
    have b := reset cur z
    have small : 0<p ∧ g≤p := by unfold p period; split <;> omega
    by_cases e : i<p
    · rw [Nat.mod_eq_of_lt e]
      by_cases f : i≤g
      · rw [gap_spec cur z _ f]
        unfold cycle
        congr 1
        change (0<i ∧ i<g) = (i≠0 ∧ i≠g)
        exact propext (by omega)
      have yes : alt=true := by unfold p period at e; split at e <;> first | assumption | omega
      simp only [yes,ite_true] at a
      have s : p=16 := by simp [p,period,yes]
      change gap y (t+g) = 16-g at a
      rw [show t+i=t+g+(i-g) by omega,gap_spec (survivesTo_mono (by change t+g+11 ≤ _; omega) live) b _ (by rw [a]; omega),a]
      unfold cycle
      change decide (0<i-g ∧ i-g<16-g) = decide (i≠0 ∧ i≠g)
      rw [decide_eq_true (by omega),decide_eq_true (by omega)]
    have step : readBit y (t+p)=false ∧ gap y (t+p)=g := by
      cases alt with
      | false => exact ⟨b,a⟩
      | true =>
        change gap y (t+g) = 16-g at a
        have m := law (t+g) (by omega) (by omega) b
        have u := reset (survivesTo_mono (by change t+g+11 ≤ _; omega) live) b
        change gap y (t+g+gap y (t+g)) = 16-gap y (t+g) at m
        have eq : t+g+gap y (t+g)=t+p := by rw [a]; unfold p period; simp; omega
        rw [eq] at u m
        rw [a, Nat.sub_sub_self (by omega)] at m
        exact ⟨u,m⟩
    have k := ih (i-p) (by omega) (t:=t+p) (n:=n-p) (survivesTo_mono (by omega) live) step.1
      (fun j l h r => law j (by omega) (by omega) r) (by omega)
    rw [step.2,show t+p+(i-p)=t+i by omega] at k
    rw [Nat.mod_eq_sub_mod (show p≤i by omega)]
    exact k

def PairAt (y j : Nat) (same : Bool) : Prop :=
  readBit y j = false ∧ decide (gap y (j+gap y j) = gap y j) = same

private theorem forced {y t : Nat} (nz : y≠0) (live : SurvivesTo y (t+(y.log2+t-869)+11)) (late : 5163≤t)
    (z : readBit y t = false) (alt : Bool) :
    ∃ j, t≤j ∧ j<t+(y.log2+t-(if alt then 869 else 1040)) ∧ PairAt y j alt := by
  apply Classical.byContradiction
  intro no
  have law (j : Nat) (lo : t≤j) (hi : j<t+(y.log2+t-(if alt then 869 else 1040)))
      (r : readBit y j = false) :
      gap y (j+gap y j) = if alt then 16-gap y j else gap y j := by
    have e : decide (gap y (j+gap y j) = gap y j) ≠ alt :=
      fun eq => no ⟨j,lo,hi,r,eq⟩
    have g (k : Nat) : gap y k=6 ∨ gap y k=10 := by unfold gap; split <;> simp
    have a := g j
    have b := g (j+gap y j)
    cases alt
    · simp at e; exact e
    · simp at e ⊢; omega
  have l : SurvivesTo y (t+(y.log2+t-(if alt then 869 else 1040))+11) := by
    apply survivesTo_mono _ live
    split
    · exact Nat.le_refl _
    · exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.sub_le_sub_left (by decide : 869≤1040) _) _) _
  have h := propagate l z alt law
  have gs : gap y t=6 ∨ gap y t=10 := by unfold gap; split <;> simp
  cases alt
  · rcases gs with a|a
    · obtain ⟨i,b,c⟩ := six nz late
      rw [a] at h
      have sm := Nat.lt_of_lt_of_le b (Nat.sub_le_sub_left (by decide : 1040≤1108) (y.log2+t))
      exact c (h i sm)
    · obtain ⟨i,b,c⟩ := ten nz late
      rw [a] at h
      exact c (h i b)
  · rcases gs with a|a
    · obtain ⟨i,b,c⟩ := sixTen nz late
      rw [a] at h
      exact c (h i b)
    · obtain ⟨i,b,c⟩ := tenSix nz late
      rw [a] at h
      exact c (h i b)

/-- A sufficiently long B35 survivor must exhibit both kinds of adjacent gap pair.
The bounds refer to the start of each pair, measured in ticks. -/
theorem finite_both {y t : Nat} (nz : y≠0) (live : SurvivesTo y (t+(y.log2+t-869)+11)) (late : 5163≤t)
    (z : readBit y t = false) :
    (∃ j, t≤j ∧ j<t+(y.log2+t-1040) ∧ PairAt y j false) ∧
    (∃ j, t≤j ∧ j<t+(y.log2+t-869) ∧ PairAt y j true) :=
  ⟨forced nz live late z false, forced nz live late z true⟩

theorem both {y t : Nat} (live : Immortal y) (late : 5163≤t)
    (z : readBit y t = false) :
    (∃ j, t≤j ∧ j<t+(y.log2+t-1040) ∧ PairAt y j false) ∧
    (∃ j, t≤j ∧ j<t+(y.log2+t-869) ∧ PairAt y j true) :=
  finite_both (nonzero live) (live _) late z

#print axioms finite_both
#print axioms both

theorem nearby {y : Nat} (s : Nat) (ok : SurvivesTo y (s+11)) :
    ∃ t, s≤t ∧ t≤s+9 ∧ readBit y t = false := by
  induction s with
  | zero =>
    have a := survivesTo_mono (by decide : 1≤0+11) ok
    refine ⟨0,by decide,by decide,?_⟩
    change (!readBit y 0 && true) = true at a
    simpa using a
  | succ s ih =>
    obtain ⟨t,l,h,r⟩ := ih (survivesTo_mono (by omega) ok)
    by_cases e : t=s
    · subst t
      have g : gap y s=6 ∨ gap y s=10 := by unfold gap; split <;> simp
      exact ⟨s+gap y s,by omega,by omega,reset (survivesTo_mono (by omega) ok) r⟩
    exact ⟨t,by omega,by omega,r⟩

/-- The starting time s need not be a reset. -/
theorem window {y s : Nat} (nz : y≠0) (late : 5163≤s)
    (ok : SurvivesTo y (y.log2+2*s-840)) :
    (∃ j, s≤j ∧ j<y.log2+2*s-1022 ∧ PairAt y j false) ∧
    (∃ j, s≤j ∧ j<y.log2+2*s-851 ∧ PairAt y j true) := by
  obtain ⟨t,l,h,r⟩ := nearby s (survivesTo_mono (by omega) ok)
  obtain ⟨⟨u,a,b,c⟩,⟨v,d,e,f⟩⟩ := finite_both nz
    (survivesTo_mono (by omega) ok) (Nat.le_trans late l) r
  exact ⟨⟨u,by omega,by omega,c⟩,⟨v,by omega,by omega,f⟩⟩

#print axioms window
end MixedClock
