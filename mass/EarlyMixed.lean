import PhaseTransfer
import GapPairs
import PhaseStep
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins HeadBand MassFrontier
namespace MixedClock

def avoids (z b d : Nat) : Bool :=
  s100.all fun h => (List.range d).all fun j =>
    (z >>> (b+j)) % 2^17 != h % 2^17

theorem incompatible {x q b d p z : Nat} {w : Nat → Bool}
    (mem : x >>> q ∈ s100) (lo : b≤q) (pos : 0<p) (shift : 0<d)
    (ok : cert z b d p w = true) (away : avoids z b d = true)
    (tr : trace z (b+d+17) = (List.range (b+d+17)).map (fun i => w (i%p)))
    (same : ∀ i, i<q+18 → readBit x i = w (i%p)) : False := by
  have rep := repeat_from pos ok same
  have eq : x%2^(min (q+18) (b+d+17)) = z%2^(min (q+18) (b+d+17)) := by
    apply (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mp
    apply List.ext_getElem
    · rw [trace_length,trace_length]
    intro i hi _
    rw [trace_length] at hi
    have e := trace_getElem z (b+d+17) i (by omega)
    simp only [tr,List.getElem_map,List.getElem_range] at e
    rw [trace_getElem _ _ _ hi,trace_getElem _ _ _ hi,← e]
    exact same i (by omega)
  have go (m : Nat) (l : b≤m) (u : m≤q) :
      (x >>> m) % 2^17 ≠ (x >>> q) % 2^17 := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      by_cases a : m<b+d
      · have bad := List.all_eq_true.mp (List.all_eq_true.mp away _ mem) (m-b)
          (List.mem_range.mpr (by omega))
        rw [Nat.add_sub_of_le l,bne_iff_ne] at bad
        suffices f : (x >>> m) % 2^17 = (z >>> m) % 2^17 by rw [f]; exact bad
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_shiftRight]
        by_cases h : i<17
        · have k := congrArg (fun v : Nat => v.testBit (m+i)) eq
          have top : m+i<min (q+18) (b+d+17) := by omega
          simp only [Nat.testBit_mod_two_pow,decide_eq_true top,Bool.true_and] at k
          rw [k]
        simp [h]
      · have f : (x >>> m) % 2^17 = (x >>> (m-d)) % 2^17 := by
          apply Nat.eq_of_testBit_eq
          intro i
          rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_shiftRight]
          by_cases h : i<17
          · have k := rep (m-d+i) (by omega) 0 (by omega)
            rw [show m-d+i+d=m+i by omega] at k
            exact congrArg (fun v => decide (i<17) && v) k.symm
          simp [h]
        rw [f]
        exact ih (m-d) (by omega) (by omega) (by omega)
  exact go q lo (by omega) rfl

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem earlySix {x q : Nat} (mem : x >>> q ∈ s100) (lo : 38≤q)
    (same : ∀ i, i<q+18 → readBit x i = cycle 6 (i%6)) : False :=
  incompatible (z:=1827634073285879693999159996694)
    (b:=0) (d:=84) mem (by omega) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) same

theorem earlyTen {x q : Nat} (mem : x >>> q ∈ s100) (lo : 38≤q)
    (same : ∀ i, i<q+18 → readBit x i = cycle 10 (i%10)) : False :=
  incompatible (z:=1512217996445621539439499338405301895721945293160790)
    (b:=0) (d:=155) mem (by omega) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) same

theorem earlySixTen {x q : Nat} (mem : x >>> q ∈ s100) (lo : 38≤q)
    (same : ∀ i, i<q+18 → readBit x i = cycle 6 (i%16)) : False :=
  incompatible (z:=1380227398481382737168258153051824028966529990200873114303830395490256702280381123012742292988656729027014286524694)
    (b:=38) (d:=325) mem (by omega) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) same

theorem earlyTenSix {x q : Nat} (mem : x >>> q ∈ s100) (lo : 38≤q)
    (same : ∀ i, i<q+18 → readBit x i = cycle 10 (i%16)) : False :=
  incompatible (z:=3854818806670333808922378082973086272773092887804560157561313882952089390215644143844576106342423012934033942217046)
    (b:=38) (d:=325) mem (by omega) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) same

theorem stays {y q : Nat} (mem : y >>> q ∈ s100) (t : Nat) :
    iter F t y >>> (q+t) ∈ s100 := by
  rw [iter_F_shiftRight]
  have step : s100.all (fun v => decide (R v ∈ s100)) = true := by decide +kernel
  induction t with
  | zero => exact mem
  | succ t ih => rw [iterR_succ']; exact of_decide_eq_true (List.all_eq_true.mp step _ ih)

/-- The early test uses just the leading hundred bits and B35 acceptance. -/
theorem early {y q t : Nat} (mem : y >>> q ∈ s100) (lo : 38≤q)
    (live : SurvivesTo y (t+(q+t+18)+11)) (z : readBit y t = false) (alt : Bool) :
    ∃ j, t≤j ∧ j<t+(q+t+18) ∧ PairAt y j alt := by
  apply Classical.byContradiction
  intro no
  have law (j : Nat) (lo : t≤j) (hi : j<t+(q+t+18))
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
  have h (i : Nat) (hi : i<q+t+18) :
      readBit (iter F t y) i = cycle (gap y t) (i%period alt (gap y t)) := by
    unfold readBit
    rw [← iter_F_add]
    exact propagate live z alt law i hi
  have gs : gap y t=6 ∨ gap y t=10 := by unfold gap; split <;> simp
  have m := stays mem t
  have l : 38≤q+t := by omega
  cases alt
  · rcases gs with a|a
    · rw [a] at h; exact earlySix m l h
    · rw [a] at h; exact earlyTen m l h
  · rcases gs with a|a
    · rw [a] at h; exact earlySixTen m l h
    · rw [a] at h; exact earlyTenSix m l h

#print axioms early

/-- The fixed suffix supplies a reset at tick 74. -/
theorem coded {y k h : Nat} (row : PhaseStep.Row k h y) (head : h ∈ Frame80.reps)
    (wide : 137≤k) (live : SurvivesTo y (k+78)) (same : Bool) :
    ∃ j, 74≤j ∧ j<k+67 ∧ PairAt y j same := by
  have mem : y >>> (k-99) ∈ s100 := by
    rw [row.2.2.2.2]
    have sub : Frame80.reps.all (fun v => decide (v ∈ s100)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp sub _ head)
  have eq : y%2^80 = Frame80.code%2^80 :=
    row.2.2.2.1.trans (by decide +kernel)
  have tr := (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mpr eq
  have a := congrArg (fun w : List Bool => w[74]?) tr
  rw [List.getElem?_eq_getElem (by rw [trace_length]; decide),
    List.getElem?_eq_getElem (by rw [trace_length]; decide),
    trace_getElem _ _ _ (by decide),trace_getElem _ _ _ (by decide),Option.some.injEq] at a
  have z : readBit y 74 = false := a.trans (by decide +kernel)
  obtain ⟨j,l,r,f⟩ := early mem (by omega) (by rw [show 74+(k-99+74+18)+11=k+78 by omega]; exact live) z same
  exact ⟨j,l,by omega,f⟩

#print axioms coded
end MixedClock
