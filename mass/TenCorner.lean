import TenStretch
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier MixedClock
namespace CountLift.Header.TenFilm.Corner
set_option maxHeartbeats 10000000
set_option maxRecDepth 30000

/-- Each pair selects a rewind duration and a live column beyond the earlier row. -/
def picks : Array (Nat × Nat) := #[
(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,2), (1,2), (1,4),
(1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,11), (1,11), (1,12), (1,16),
(1,16), (1,16), (1,16), (1,18), (1,18), (1,19), (1,20), (4,0), (4,0), (1,23),
(1,24), (1,25), (4,5), (4,5), (4,5), (4,11), (4,11), (4,11), (4,11), (4,11),
(4,11), (4,13), (4,13), (4,15), (4,15), (4,18), (4,18), (4,18), (4,21), (4,21),
(4,21), (4,22), (8,0), (8,0), (8,0), (8,0), (8,0), (4,28), (4,29), (8,1),
(8,3), (8,3), (8,4), (8,6), (8,6), (8,8), (8,8), (8,11), (8,11), (8,11),
(8,13), (8,13), (8,16), (8,16), (8,16), (8,20), (8,20), (8,20), (8,20), (8,21),
(8,23), (8,23), (11,0), (8,27), (8,27), (8,27), (8,29), (8,29), (8,30), (8,31),
(8,32), (8,33), (8,34), (8,35), (11,13), (11,13), (11,17), (11,17), (11,17), (11,17),
(11,18), (11,20), (11,20), (11,21), (11,23), (11,23), (11,25), (11,25), (11,26), (11,28),
(11,28), (11,29), (11,30), (15,0), (15,0), (11,34), (11,34), (11,35), (11,36), (11,37),
(15,0), (15,0), (15,0), (15,1), (15,2), (15,4), (15,4), (15,7), (15,7), (15,7),
(15,8), (15,10), (15,10), (15,13), (15,13), (15,13), (15,14), (15,15), (15,16), (15,18),
(15,18), (15,20), (15,20), (15,22), (15,22), (15,23), (15,24), (15,26), (15,26), (15,27),
(15,28), (15,29), (15,30), (19,1), (15,32), (19,3), (19,4), (19,5), (19,7), (19,7),
(19,8), (19,12), (19,12), (19,12), (19,12), (19,14), (19,14), (19,15), (19,16), (19,19),
(19,19), (19,19), (19,20), (19,21), (19,23)]
def offset : Nat → Nat
  | 1 => 5
  | 4 => 25
  | 8 => 50
  | 11 => 71
  | 15 => 107
  | 19 => 133
  | _ => 0

def allowed (s : Nat) := s=1 ∨ s=4 ∨ s=8 ∨ s=11 ∨ s=15 ∨ s=19
instance (s : Nat) : Decidable (allowed s) := by unfold allowed;infer_instance

theorem certificate : ∀ u : Fin 175,
    let (s,i) := picks[u.val]!
    allowed s ∧ u.val≤offset s+s+i ∧ cell (1+offset s+i) (20-s)=true ∧
    35*(1+offset s+i)≤27*u.val+35*s+222 := by decide +kernel

theorem partialLap {X a b s : Nat} (pos : 0<a) (ok : allowed s)
    (h : Match (iter F 20 X) a 1 0 b) :
    Match (iter F (20-s) X) (a+offset s) (1+offset s) (20-s) (b+s) := by
  have h0 : Match (iter F 20 X) a 1 20 b := by
    intro i hi
    rw [h i hi]
    rfl
  have h1 := back (X:=iter F 19 X) (s:=5) (t:=19) (p:=1) (a:=a+0) (b:=b+0) (by omega) (by decide +kernel) h0
  have h2 := back (X:=iter F 18 X) (s:=4) (t:=18) (p:=6) (a:=a+5) (b:=b+1) (by omega) (by decide +kernel) h1
  have h3 := back (X:=iter F 17 X) (s:=5) (t:=17) (p:=10) (a:=a+9) (b:=b+2) (by omega) (by decide +kernel) h2
  have h4 := back (X:=iter F 16 X) (s:=11) (t:=16) (p:=15) (a:=a+14) (b:=b+3) (by omega) (by decide +kernel) h3
  have h5 := back (X:=iter F 15 X) (s:=7) (t:=15) (p:=26) (a:=a+25) (b:=b+4) (by omega) (by decide +kernel) h4
  have h6 := back (X:=iter F 14 X) (s:=8) (t:=14) (p:=33) (a:=a+32) (b:=b+5) (by omega) (by decide +kernel) h5
  have h7 := back (X:=iter F 13 X) (s:=4) (t:=13) (p:=41) (a:=a+40) (b:=b+6) (by omega) (by decide +kernel) h6
  have h8 := back (X:=iter F 12 X) (s:=6) (t:=12) (p:=45) (a:=a+44) (b:=b+7) (by omega) (by decide +kernel) h7
  have h9 := back (X:=iter F 11 X) (s:=8) (t:=11) (p:=51) (a:=a+50) (b:=b+8) (by omega) (by decide +kernel) h8
  have h10 := back (X:=iter F 10 X) (s:=7) (t:=10) (p:=59) (a:=a+58) (b:=b+9) (by omega) (by decide +kernel) h9
  have h11 := back (X:=iter F 9 X) (s:=6) (t:=9) (p:=66) (a:=a+65) (b:=b+10) (by omega) (by decide +kernel) h10
  have h12 := back (X:=iter F 8 X) (s:=13) (t:=8) (p:=72) (a:=a+71) (b:=b+11) (by omega) (by decide +kernel) h11
  have h13 := back (X:=iter F 7 X) (s:=10) (t:=7) (p:=85) (a:=a+84) (b:=b+12) (by omega) (by decide +kernel) h12
  have h14 := back (X:=iter F 6 X) (s:=4) (t:=6) (p:=95) (a:=a+94) (b:=b+13) (by omega) (by decide +kernel) h13
  have h15 := back (X:=iter F 5 X) (s:=9) (t:=5) (p:=99) (a:=a+98) (b:=b+14) (by omega) (by decide +kernel) h14
  have h16 := back (X:=iter F 4 X) (s:=6) (t:=4) (p:=108) (a:=a+107) (b:=b+15) (by omega) (by decide +kernel) h15
  have h17 := back (X:=iter F 3 X) (s:=12) (t:=3) (p:=114) (a:=a+113) (b:=b+16) (by omega) (by decide +kernel) h16
  have h18 := back (X:=iter F 2 X) (s:=4) (t:=2) (p:=126) (a:=a+125) (b:=b+17) (by omega) (by decide +kernel) h17
  have h19 := back (X:=iter F 1 X) (s:=4) (t:=1) (p:=130) (a:=a+129) (b:=b+18) (by omega) (by decide +kernel) h18
  rcases ok with rfl|rfl|rfl|rfl|rfl|rfl
  · exact h1
  · exact h4
  · exact h8
  · exact h11
  · exact h15
  · exact h19

theorem sharpSlope {Y t k : Nat} (nz : Y≠0) (late : 20*((Y.log2+t)/175)+20≤t)
    (h : Ten (iter F t Y) k) : 35*k≤27*(Y.log2+t)+222 := by
  let n := (Y.log2+t)/175
  let u : Fin 175 := ⟨(Y.log2+t)%175,by omega⟩
  have eq : Y.log2+t=175*n+u.val := by unfold n u;dsimp;omega
  have l : 20*n+20≤t := late
  have ch := certificate u
  cases e : picks[u.val]! with
  | mk s i =>
    rw [e] at ch
    obtain ⟨ok,le,live,cap⟩ := ch
    have sl : s≤20 := by unfold allowed at ok;omega
    have r := rewind h n (by omega)
    rw [show t-20*n=t-20*n-20+20 by omega,iter_F_add] at r
    have p := partialLap (by omega) ok r
    rw [←iter_F_add,show t-20*n-20+(20-s)=t-20*n-s by omega] at p
    apply Nat.le_of_not_gt
    intro bad
    have f := p i (by omega)
    have top := (Rule30PeriodTwoWidth13.iter_top Y nz (t-20*n-s)).1
    rw [live,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le top
      (Nat.pow_le_pow_right (by decide) (by omega)))] at f
    exact Bool.false_ne_true f
#print axioms sharpSlope
end CountLift.Header.TenFilm.Corner
