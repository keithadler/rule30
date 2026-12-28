import HeaderUniform
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint Repeat84 MixedClock
namespace CountLift.Header.Spatial
set_option maxHeartbeats 3000000

/-- Scan from the low end for the first departure from the 84-bit wave. -/
def scan (X : Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let a := scan X n
    if a<n then a else if X.testBit n=wave.testBit (n%84) then n+1 else n

theorem scan_spec (X n : Nat) :
    scan X n≤n ∧ (∀ i, i<scan X n → X.testBit i=wave.testBit (i%84)) ∧
    (scan X n<n → X.testBit (scan X n)≠wave.testBit (scan X n%84)) := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    by_cases h : scan X n<n
    · rw [scan,ite_eq_left h]
      exact ⟨by omega,ih.2.1,fun _ => ih.2.2 h⟩
    have e : scan X n=n := by omega
    rw [scan,ite_eq_right h]
    split
    · rename_i eq
      refine ⟨by omega,?_,by omega⟩
      intro i hi
      by_cases a : i=n
      · rwa [a]
      exact ih.2.1 i (by omega)
    · rename_i eq
      exact ⟨by omega,fun i l => ih.2.1 _ (by omega),fun _ => eq⟩

theorem agrees (X n : Nat) :
    (∀ i, i<n → X.testBit i=wave.testBit (i%84)) ↔
    (∀ i, i<n → readBit X i=clock i) := by
  let Z := rep wave (n+1) 0
  have eq := (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection n X Z []).1
  constructor
  · intro a i hi
    have e : trace X n=trace Z n := by
      apply eq.mpr
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
      by_cases l : j<n
      · rw [a j l,tileBit _ _ (by omega : j<84*(n+1))]
      simp [l]
    have g := congrArg (fun w : List Bool => w[i]?) e
    simp only [List.getElem?_eq_getElem (by rw [trace_length];omega : i<(trace X n).length),
      List.getElem?_eq_getElem (by rw [trace_length];omega : i<(trace Z n).length),
      trace_getElem _ _ _ hi,Option.some.injEq] at g
    exact g.trans (wave_read n 0 i (by omega))
  intro a i hi
  have e : X%2^n=Z%2^n := by
    apply eq.mp
    apply List.ext_getElem
    · simp [trace_length]
    intro j hj _
    rw [trace_length] at hj
    rw [trace_getElem _ _ _ hj,trace_getElem _ _ _ hj]
    exact (a j hj).trans (wave_read n 0 j (by omega)).symm
  have g := congrArg (fun x : Nat => x.testBit i) e
  simp only [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and] at g
  exact g.trans (tileBit _ _ (by omega : i<84*(n+1)))

theorem first {Y t u n : Nat} (s : Step Y t u) (bound : u-t+6<n) :
    scan (iter F t Y) n=u-t+6 := by
  obtain ⟨l,⟨z,g,_⟩,_,p⟩ := s
  let X := iter F t Y
  have same := (agrees X (u-t+6)).mpr (fun i hi => (reading _ _ _).trans (p i hi))
  obtain ⟨le,a,b⟩ := scan_spec X n
  change scan X n=_
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro h
    have m := p (u-t) (by omega)
    rw [Nat.add_sub_of_le l,z] at m
    have div : (u-t)%6=0 := by
      apply Classical.byContradiction
      intro ne
      simp [clock,ne] at m
    have q := (agrees X _).mp a _ h
    unfold X at q
    rw [reading,← Nat.add_assoc,Nat.add_sub_of_le l,show clock (u-t+6)=false by simp [clock,div]] at q
    simp [gap,q] at g
  apply Nat.le_of_not_gt
  intro h
  exact b (by omega) (same _ h)

#print axioms first

def advance (Y r t : Nat) : Option Nat :=
  let k := scan (iter F t Y) (r+61+t)
  let u := t+(k-6)
  if 6≤k ∧ readBit Y u=false ∧ gap Y u=10 ∧ readBit Y (u+10)=false ∧
      trace (iter F u Y) 10=block10 then some (u+10) else none

theorem advance_iff {Y c t r v : Nat} (mem : c∈MarkerBand.band)
    (top : Y >>> (r+50)=iterR 50 c) :
    advance Y r t=some v ↔ ∃ u, Step Y t u ∧ v=u+10 := by
  constructor
  · unfold advance
    dsimp only
    split
    · rename_i h
      intro a
      let k := scan (iter F t Y) (r+61+t)
      refine ⟨t+(k-6),⟨by omega,⟨h.2.1,h.2.2.1,h.2.2.2.1⟩,h.2.2.2.2,?_⟩,(Option.some.inj a).symm⟩
      intro i l
      rw [← reading]
      exact (agrees _ _).mp (scan_spec _ (r+61+t)).2.1 i (by unfold k at l;omega)
    simp
  rintro ⟨u,s,rfl⟩
  obtain ⟨i,h,ne⟩ := mismatch (band mem top t)
  have bd : u-t+6<r+61+t := by
    apply Nat.lt_of_not_ge
    intro a
    exact ne ((reading _ _ _).trans (s.2.2.2 i (by omega)))
  have l := s.1
  simp only [advance,first s bd,Nat.add_sub_cancel,Nat.add_sub_of_le l]
  rw [ite_eq_left ⟨by omega,s.2.1.1,s.2.1.2.1,s.2.1.2.2,s.2.2.1⟩]

def walk (Y r t : Nat) : Nat → Option Nat
  | 0 => some t
  | n+1 => (walk Y r t n).bind (advance Y r)

theorem walk_iff {Y c t r n v : Nat} (mem : c∈MarkerBand.band)
    (top : Y >>> (r+50)=iterR 50 c) : walk Y r t n=some v ↔ Chain Y t n v := by
  induction n generalizing v with
  | zero => simp [walk,Chain,eq_comm]
  | succ n ih =>
    rw [walk,Option.bind_eq_some_iff,Chain]
    apply exists_congr; intro a
    rw [ih,advance_iff mem top]
    constructor
    · rintro ⟨p,u,s,e⟩;exact ⟨u,p,s,e⟩
    rintro ⟨u,p,s,e⟩;exact ⟨p,u,s,e⟩

#print axioms walk_iff
end CountLift.Header.Spatial
