import HeaderBarrier
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Endpoint Repeat84 MixedClock
namespace CountLift.Header.Barrier
open Spatial
set_option maxHeartbeats 3000000

/-- Early failure check at the current reset. -/
def touches (Y r t : Nat) := scan (iter F t Y) (r+50+t) = r+50+t

theorem abort (cycles : AllCycles) {Y r c n v : Nat} (mem : c∈MarkerBand.band)
    (top : Y >>> (r+50)=iterR 50 c) (low : Y%2^102=Deep.code)
    (atV : walk Y r 96 n=some v) (hit : touches Y r v) :
    ¬SurvivesTo Y (r+70+2*v) ∧ walk Y r 96 (n+3)=none := by
  have p := (walk_iff mem top).mp atV
  have lo := (count p).1
  have z := lastZero (Deep.observations low).2.1 p
  have dead : ¬SurvivesTo Y (r+70+2*v) :=
    fun s => (Nat.ne_of_lt (barrier cycles mem top (by omega) z s)) hit
  refine ⟨dead,?_⟩
  cases h : walk Y r 96 (n+3) with
  | none => rfl
  | some w =>
    have b := (walk_iff mem top).mp h
    have live := accepted (ninePrefix low) b (by omega)
    obtain ⟨a,u,i,j,rfl⟩ := b
    obtain ⟨b,y,k,l,rfl⟩ := i
    obtain ⟨d,x,m,q,rfl⟩ := k
    have same := unique p m
    subst d
    have bd : r+50+v≤x-v+6 := by
      apply Nat.le_of_not_gt
      intro lt
      unfold touches at hit
      rw [first q lt] at hit
      omega
    have l₁ := l.1
    have l₂ := j.1
    exact False.elim (dead (survivesTo_mono (by omega) live))

def inside (Y r : Nat) : Nat → Option Nat
  | 0 => some 96
  | n+1 => (inside Y r n).bind fun v =>
      if scan (iter F v Y) (r+50+v) < r+50+v then advance Y r v else none

theorem sound {Y r n v : Nat} (h : inside Y r n=some v) : walk Y r 96 n=some v := by
  induction n generalizing v with
  | zero => exact h
  | succ n ih =>
    rw [inside,Option.bind_eq_some_iff] at h
    obtain ⟨a,p,g⟩ := h
    rw [walk,ih p]
    split at g
    · exact g
    contradiction

theorem transfer (cycles : AllCycles) {Y r c n v : Nat} (mem : c∈MarkerBand.band)
    (top : Y >>> (r+50)=iterR 50 c) (low : Y%2^102=Deep.code)
    (p : walk Y r 96 (n+2)=some v) : ∃ u, inside Y r n=some u := by
  induction n generalizing v with
  | zero => exact ⟨96,rfl⟩
  | succ n ih =>
    have q := p
    rw [show n+1+2=n+2+1 by omega,walk,Option.bind_eq_some_iff] at q
    obtain ⟨a,h,_⟩ := q
    obtain ⟨b,e⟩ := ih h
    have atB := sound e
    have ok : scan (iter F b Y) (r+50+b)<r+50+b := by
      apply Nat.lt_of_le_of_ne (scan_spec _ _).1
      intro hit
      have g := (abort cycles mem top low atB hit).2
      rw [show n+1+2=n+3 by omega,g] at p
      contradiction
    rw [walk,Option.bind_eq_some_iff] at h
    obtain ⟨u,f,_⟩ := h
    rw [walk,atB] at f
    refine ⟨u,?_⟩
    rw [inside,e,Option.bind_some,ite_eq_left ok]
    exact f

theorem terminate_iff (cycles : AllCycles) :
    MassDiverges ↔ ∀ b∈tips, ∀ c, Fits b c → ∀ p, p<16 → ∀ M,
    ∃ m n, M≤m ∧ ∀ Y : Nat, Y >>> (Deep.index p m+50)=iterR 50 c →
      Y%2^102=Deep.code → inside Y (Deep.index p m) n=none := by
  rw [walk_mass_iff]
  constructor
  · intro tests b tip c fit p hp M
    obtain ⟨m,n,l,f⟩ := tests b tip c fit p hp M
    refine ⟨m,n,l,?_⟩
    intro Y top low
    cases h : inside Y (Deep.index p m) n with
    | none => rfl
    | some v =>
      have a := sound h
      rw [f Y top low] at a
      contradiction
  intro tests b tip c fit p hp M
  obtain ⟨m,n,l,f⟩ := tests b tip c fit p hp M
  refine ⟨m,n+2,l,?_⟩
  intro Y top low
  cases h : walk Y (Deep.index p m) 96 (n+2) with
  | none => rfl
  | some v =>
    obtain ⟨u,a⟩ := transfer cycles fit.1 top low h
    rw [f Y top low] at a
    contradiction
end CountLift.Header.Barrier
