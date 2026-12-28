import HeaderStop
import WaveEndpoint
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Endpoint Repeat84 MixedClock
namespace CountLift.Header.Barrier
open Spatial
set_option maxHeartbeats 3000000

def AllCycles := ∀ {a b : Nat}, a<84 → b∈MarkerBand.band → WaveReturn.Stop a b

theorem deadline (cycles : AllCycles) {q X : Nat} (large : 84≤q)
    (h : X >>> q∈MarkerBand.band)
    (pre : ∀ i, i<q → readBit X i=clock i) : ¬SurvivesTo X (q+20) := by
  let m := q/84-1
  let a := q%84
  have eq : q=84*(m+1)+a := by unfold m a;omega
  have s := WaveReturn.exact_form (m:=m) (r:=a) (y:=X) (b:=X >>> q) (by unfold a;omega)
    (by rw [← eq]) (by rw [← eq];exact pre)
  intro live
  apply cycles (a:=a) (by unfold a;omega) h m
  rwa [← s,← eq]

/-- The clock cannot consume the entire free portion, even after an
arbitrary history. Only the reset and its future are used. -/
theorem barrier (cycles : AllCycles) {Y r c t : Nat} (mem : c∈MarkerBand.band)
    (top : Y >>> (r+50)=iterR 50 c) (big : 84≤r+50+t) (z : readBit Y t=false)
    (s : SurvivesTo Y (r+70+2*t)) :
    scan (iter F t Y) (r+50+t)<r+50+t := by
  have even : t%2=0 := by
    apply Classical.byContradiction
    intro n
    have a := odd_read (h:=t) (by omega) (survivesTo_mono (by omega) s)
    rw [z] at a; contradiction
  have f := survivesTo_shift_at_even_zero Y (t/2) (r+50+t+20) (survivesTo_mono (by omega) s)
  rw [show 2*(t/2)=t by omega] at f
  apply Nat.lt_of_not_ge
  intro h
  apply deadline cycles big (band mem top t) _ (f z).1
  have p := (agrees _ _).mp (scan_spec (iter F t Y) (r+50+t)).2.1
  exact fun i l => p i (by omega)

theorem small (cycles : AllCycles) {Y r c t u : Nat} (mem : c∈MarkerBand.band)
    (top : Y >>> (r+50)=iterR 50 c) (big : 84≤r+50+t) (z : readBit Y t=false)
    (jump : Step Y t u) (s : SurvivesTo Y (u+31)) :
    u+10≤r+53+2*t := by
  apply Nat.le_of_not_gt
  intro lt
  have h := barrier cycles mem top big z (survivesTo_mono (by omega) s)
  have a := (scan_spec (iter F t Y) (r+50+t)).2.2 h
  apply a
  apply (agrees (iter F t Y) (u-t+6)).mpr _ _ (by omega)
  intro i hi
  exact (reading _ _ _).trans (jump.2.2.2 _ hi)

def cost (r t : Nat) : Nat → Nat
  | 0 => t
  | n+1 => r+53+2*cost r t n

theorem exactCost (r t n : Nat) : cost r t n + (r+53) = 2^n*(t+(r+53)) := by
  induction n with
  | zero => simp [cost]
  | succ n ih =>
    rw [cost,Nat.pow_succ',Nat.mul_assoc,← ih]
    omega

theorem lastZero {Y n t v : Nat} (z : readBit Y t=false) (h : Chain Y t n v) :
    readBit Y v=false := by
  cases n with
  | zero => change v=t at h; rwa [h]
  | succ n =>
    obtain ⟨a,u,_,s,rfl⟩ := h
    exact s.2.1.2.2

theorem costBound (cycles : AllCycles) {Y r c t n v : Nat} (mem : c∈MarkerBand.band)
    (top : Y >>> (r+50)=iterR 50 c) (big : 84≤r+50+t) (z : readBit Y t=false)
    (h : Chain Y t n v) (s : SurvivesTo Y (v+21)) : v≤cost r t n := by
  induction n generalizing v with
  | zero => change v=t at h; rw [h,cost];exact Nat.le_refl _
  | succ n ih =>
    obtain ⟨a,u,p,q,rfl⟩ := h
    have l := q.1
    have b := (count p).1
    have prev := ih p (survivesTo_mono (by omega) s)
    have a := small cycles mem top (by omega) (lastZero z p) q s
    rw [cost];omega

theorem forced (cycles : AllCycles) {Y r c t n : Nat} (mem : c∈MarkerBand.band)
    (top : Y >>> (r+50)=iterR 50 c) (big : 84≤r+50+t) (z : readBit Y t=false)
    (s : SurvivesTo Y (cost r t n+17)) :
    ∃ v, Chain Y t n v ∧ v≤cost r t n := by
  induction n with
  | zero => exact ⟨t,rfl,Nat.le_refl _⟩
  | succ n ih =>
    rw [cost] at s ⊢
    obtain ⟨a,p,l⟩ := ih (survivesTo_mono (by omega) s)
    have a0 := lastZero z p
    have lo := (count p).1
    obtain ⟨u,j,_⟩ := step mem top a0 (survivesTo_mono (by omega) s)
    have b := barrier cycles mem top (by omega) a0 (survivesTo_mono (by omega) s)
    have h := (scan_spec (iter F a Y) (r+50+a)).2.2 b
    have k : u-a+6<r+50+a := by
      apply Nat.lt_of_not_ge
      intro no
      apply h
      exact (agrees _ (u-a+6)).mpr (fun i hi => (reading _ _ _).trans (j.2.2.2 _ hi))
        _ (by omega)
    exact ⟨u+10,⟨a,u,p,j,rfl⟩,by omega⟩

/-- At most two more jumps can succeed after crossing the clock boundary. -/
theorem twoMore (cycles : AllCycles) {Y r c t n v : Nat} (mem : c∈MarkerBand.band)
    (top : Y >>> (r+50)=iterR 50 c) (big : 84≤r+50+t)
    (pref : Blocks (trace Y t)) (z : readBit Y t=false)
    (path : walk Y r t n=some v) (over : cost r t n<v) :
    walk Y r t (n+2)=none := by
  have a := (walk_iff mem top).mp path
  cases e : walk Y r t (n+2) with
  | none => rfl
  | some w =>
    have b := (walk_iff mem top).mp e
    have s := accepted pref b (by omega)
    obtain ⟨d,j,p,q,rfl⟩ := b
    obtain ⟨x,i,h,k,rfl⟩ := p
    have u := unique a h
    have := q.1
    have := k.1
    exact False.elim (Nat.not_lt_of_ge (costBound cycles mem top big z a
      (survivesTo_mono (by omega) s)) over)

end CountLift.Header.Barrier
