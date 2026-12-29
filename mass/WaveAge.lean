import WavePullback
import HeaderPair
import HeaderTrigger
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint Repeat84 MixedClock
namespace CountLift.Header.Pullback
open Spatial Barrier

theorem below {Y c r t : Nat} (mem : c∈MarkerBand.band)
    (top : Y >>> (r+50)=iterR 50 c) (late : 11≤t) :
    departure (iter F t Y)<r+50+t := by
  by_cases b : 14*t≤r+49
  · have := early (t:=t) mem top b
    omega
  have := framed (t:=t) mem top (by omega)
  omega

theorem shortScan {X q : Nat} (lt : departure X<q) : scan X q<q := by
  apply Nat.lt_of_not_ge
  intro h
  exact (scan_spec X _).2.2 (found X) ((scan_spec X q).2.1 (departure X) (by omega))

theorem redundant {Y c r : Nat} (mem : c∈MarkerBand.band)
    (top : Y >>> (r+50)=iterR 50 c) (n : Nat) :
    inside Y r n = walk Y r 96 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [inside,walk,ih]
    cases h : walk Y r 96 n with
    | none => rfl
    | some v =>
      have a := (Spatial.count ((walk_iff mem top).mp h)).1
      simp only [Option.bind_some,ite_eq_left (shortScan (below (t:=v) mem top (by omega)))]

theorem eventuallyInterior {Y n : Nat} (nz : Y≠0) (late : 41342+Y.log2≤4*n) :
    departure (Spatial.orbit Y n)+5500≤Y.log2+age Y n := by
  have a : 4*n≤age Y n := by
    clear late
    induction n with
    | zero => simp
    | succ n ih => rw [age];omega
  rw [evolve]
  exact avoids nz (by omega) (by omega)

def limit (r t : Nat) := max (r+64) ((28*t+13*r+830)/15)

def budget (r t : Nat) : Nat → Nat
  | 0 => t
  | n+1 => limit r (budget r t n)

theorem bound {Y c r : Nat} (mem : c∈MarkerBand.band)
    (top : Y >>> (r+50)=iterR 50 c) (t : Nat) :
    t+departure (iter F t Y)+4≤limit r t := by
  unfold limit
  by_cases b : 14*t≤r+49
  · have := early (t:=t) mem top b
    omega
  have := framed (t:=t) mem top (by omega)
  omega

theorem ageBound {Y c r : Nat} (mem : c∈MarkerBand.band)
    (top : Y >>> (r+50)=iterR 50 c) (n : Nat) :
    age Y n≤budget r 0 n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [age,evolve,budget]
    have h := bound mem top (age Y n)
    unfold limit at *
    omega

theorem rate {r t : Nat} (base : r+53≤t) (n : Nat) :
    15^n*(r+64+budget r t n)≤28^n*(r+64+t) := by
  induction n with
  | zero => simp [budget]
  | succ n ih =>
    have lo : t≤budget r t n := by
      clear ih
      induction n with
      | zero => exact Nat.le_refl _
      | succ n h => rw [budget];unfold limit;omega
    have h : 15*(r+64+limit r (budget r t n))≤28*(r+64+budget r t n) := by
      unfold limit
      omega
    rw [budget,Nat.pow_succ,Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_left (15^n) h) ?_
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left 28 ih

#print axioms redundant
#print axioms eventuallyInterior
#print axioms ageBound
#print axioms rate
end CountLift.Header.Pullback
