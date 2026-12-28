import MarkerLift
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier Endpoint Repeat84 Continuation
namespace MarkerLift
set_option maxHeartbeats 4000000

def free (p m : Nat) := width p m-26

def row (p m b : Nat) (w : List Bool) :=
  join (width p m) (seedOfTrace (fixedWord++w)) (marker b)

theorem span (p m : Nat) (hp : p<16) :
    26+free p m=width p m ∧ run (m+1)≤free p m ∧ free p m≤run (m+1)+15 := by
  have := bounds p m hp
  unfold free
  omega

theorem construct {p m b : Nat} (hp : p<16) {w : List Bool} (l : w.length=free p m) :
    row p m b w >>> width p m=marker b ∧ trace (row p m b w) 26=fixedWord ∧
    trace (iter F 26 (row p m b w)) (free p m)=w := by
  have len : (fixedWord++w).length=width p m := by
    rw [List.length_append,fixedWord_valid.2,l,(span p m hp).1]
  obtain ⟨lt,tr⟩ := seedOfTrace_spec (fixedWord++w)
  rw [len] at lt tr
  have t : trace (row p m b w) (width p m)=fixedWord++w := by
    apply Eq.trans _ tr
    apply (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mpr
    unfold row
    rw [Repeat84.crop]
  rw [← (span p m hp).1,trace_add] at t
  exact ⟨Repeat84.drop _ _ _ lt,List.append_inj_left t (by rw [trace_length,fixedWord_valid.2]),
    List.append_inj_right t (by rw [trace_length,fixedWord_valid.2])⟩

def allSix (n : Nat) (w : List Bool) :=
  (List.range n).all fun i => decide (w[i]?=some (clock i))

theorem skip {n h Y : Nat} (le : n≤h) (ten : FirstTen.NextTen Y n) :
    allSix n (trace Y h)=false := by
  obtain ⟨j,lt,z,g,before⟩ := ten
  have r := before j (by omega)
  rw [z] at r
  have d : j%6=0 := by apply Classical.byContradiction; intro bad; simp [clock,bad] at r
  apply Bool.eq_false_iff.mpr
  intro ok
  have t := of_decide_eq_true (List.all_eq_true.mp ok _ (List.mem_range.mpr lt))
  rw [List.getElem?_eq_getElem (by rw [trace_length];omega),trace_getElem _ _ _ (by omega),
      Option.some.injEq] at t
  change readBit Y (j+6)=clock (j+6) at t
  unfold MixedClock.gap at g
  simp [t,clock,d] at g

/-- H is the number of extra observations beyond the free region.
The first 26 observations are fixed, and the long six-only branch is omitted. -/
def check (p m b H : Nat) : Bool :=
  (acceptedWords (free p m)).all fun w =>
    allSix (run (m+1)) w ||
      !(accept (trace (iter F 26 (row p m b w)) (free p m+H)))

theorem sound {p m b H : Nat} (hp : p<16) (test : check p m b H=true) :
    Reject p m b (free p m+H) := by
  intro Z head tr ten live
  let w := trace (iter F 26 Z) (free p m)
  have mem : w∈acceptedWords (free p m) := (mem_acceptedWords_iff _ _).mpr
    ⟨trace_length _ _,survivesTo_mono (by omega) live⟩
  have ok := List.all_eq_true.mp test _ mem
  rw [skip (span p m hp).2.1 ten,Bool.false_or] at ok
  have t : trace Z (width p m)=fixedWord++w := by
    rw [← (span p m hp).1,trace_add,tr]
  obtain ⟨lt,eq⟩ := seedOfTrace_spec (trace Z (width p m))
  rw [trace_length] at lt eq
  have low := (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mp eq
  rw [Nat.mod_eq_of_lt lt,t] at low
  have id : Z=row p m b w := by
    have e := Repeat84.split Z (width p m)
    rw [← low,head] at e
    exact e
  unfold SurvivesTo at live
  rw [← id,live] at ok
  contradiction

theorem complete {p m b H : Nat} (hp : p<16) (tip : b∈tips) (test : Reject p m b H) :
    check p m b (H+88)=true := by
  apply List.all_eq_true.mpr
  intro w mem
  obtain ⟨head,tr,_⟩ := construct (b:=b) hp ((mem_acceptedWords_iff _ _).mp mem).1
  rw [Bool.or_eq_true]
  right
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro live
  have low := (span p m hp).2.1
  exact test _ head tr (after_two hp tip head (survivesTo_mono (by omega) live))
    (survivesTo_mono (by omega) live)

theorem check_iff : MassDiverges ↔ ∀ b∈tips, ∀ p, p<16 → ∀ M,
    ∃ m H, M≤m ∧ check p m b H=true := by
  rw [MarkerLift.mass_iff]
  constructor
  · intro f b tip p hp M
    obtain ⟨m,H,l,t⟩ := f b tip p hp M
    exact ⟨m,H+88,l,complete hp tip t⟩
  intro f b tip p hp M
  obtain ⟨m,H,l,t⟩ := f b tip p hp M
  exact ⟨m,free p m+H,l,sound hp t⟩
#print axioms construct
#print axioms skip
#print axioms check_iff
end MarkerLift
