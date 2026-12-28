import HeadUniform
import GapPairs
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Frame80 MassFrontier Repeat84 MixedClock
namespace HeadOrbit

theorem firstTen {k h y : Nat} (wide : 257≤k) (head : h∈reps)
    (row : PhaseStep.Row k h y) (live : SurvivesTo y (k-80)) :
    ∃ j, 74≤j ∧ j+6<k-99 ∧ readBit y j=false ∧ gap y j=10 ∧
      ∀ i, i≤j-74 → readBit y (74+i)=clock i := by
  obtain ⟨i,lt,bad⟩ := earlyDeviation wide head row live
  have eq0 : readBit y (74+i) = readBit (iter F 74 y) i := by unfold readBit; rw [iter_F_add]
  rw [← eq0] at bad
  let P (t : Nat) := readBit y (74+t) ≠ clock t
  have least (n : Nat) (hn : P n) : ∃ t, t≤n ∧ P t ∧ ∀ u, u<t → ¬P u := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases e : ∃ u, u<n ∧ P u
      · obtain ⟨u,ltu,p⟩ := e
        obtain ⟨t,l,b,hb⟩ := ih u ltu p
        exact ⟨t,by omega,b,hb⟩
      exact ⟨n,Nat.le_refl _,hn,fun u l p => e ⟨u,l,p⟩⟩
  obtain ⟨t,bound,b,prior⟩ := least i bad
  unfold P at b
  have before (u : Nat) (l : u<t) : readBit y (74+u)=clock u :=
    Classical.byContradiction (prior u l)
  have pos : 0<t := by
    apply Classical.byContradiction
    intro e
    have eq := read_congr (y:=code) (n:=80) (row.2.2.2.1.trans (by decide +kernel)) 74 (by decide)
    rw [show t=0 by omega,Nat.add_zero,eq] at b
    exact b (by decide +kernel)
  let a := (t-1)/6*6
  have z := before a (by unfold a; omega)
  rw [show clock a=false by simp [clock,a]] at z
  have l : SurvivesTo y (74+a+11) := survivesTo_mono (by unfold a; omega) live
  have e := gap_spec l z (t-a) (by unfold gap a; split <;> omega)
  rw [show 74+a+(t-a)=74+t by unfold a; omega] at e
  rw [e] at b
  have g : gap y (74+a)=6 ∨ gap y (74+a)=10 := by unfold gap; split <;> simp
  unfold clock at b
  have mismatch : ¬ (0<t-a ∧ t-a<gap y (74+a) ↔ t%6 ≠ 0) := fun e => b (by simp only [e])
  refine ⟨74+a,by omega,?_,z,?_,fun u hu => before u (by unfold a at *; omega)⟩ <;>
    unfold a at * <;> omega
end HeadOrbit
