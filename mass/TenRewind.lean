import TenFilm
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier MixedClock Rule30NineTenthsRing
namespace CountLift.Header.TenFilm
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

/-- Each step pulls the right endpoint one cell farther out. The left
endpoint moves by the indicated synchronization delay. -/
theorem lap {X a b : Nat} (pos : 0<a) (h : Match (iter F 20 X) a 1 0 b) :
    Match X (a+155) 1 0 (b+20) := by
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
  have h20 := back (X:=iter F 0 X) (s:=22) (t:=0) (p:=134) (a:=a+133) (b:=b+19) (by omega) (by decide +kernel) h19
  intro i hi
  have e := h20 i hi
  change X.testBit (a+155+i)=cell (156+i) 0 at e
  rw [e]
  unfold cell column
  rw [show (156+i)%155=(1+i)%155 by omega]

theorem rewind {Y t k : Nat} (h : Ten (iter F t Y) k) (n : Nat) (le : 20*n≤t) :
    Match (iter F (t-20*n) Y) (1+155*n) 1 0 (k+20*n) := by
  induction n with
  | zero =>
    simp only [Nat.mul_zero,Nat.sub_zero,Nat.add_zero]
    intro i hi
    exact triangle h (1+i) 0 (by omega)
  | succ n ih =>
    have p := ih (by omega)
    rw [show t-20*n=t-20*(n+1)+20 by omega,iter_F_add] at p
    rw [show 1+155*(n+1)=1+155*n+155 by omega,show k+20*(n+1)=k+20*n+20 by omega]
    exact lap (by omega) p

theorem slope {Y t k : Nat} (nz : Y≠0) (late : 20*((Y.log2+t+174)/175)≤t)
    (h : Ten (iter F t Y) k) : 35*k≤27*(Y.log2+t)+4733 := by
  let n := (Y.log2+t+174)/175
  have hn : 20*n≤t ∧ Y.log2+t≤175*n ∧ 175*n≤Y.log2+t+174 := by unfold n;omega
  have r := rewind h n hn.1
  have top := (Rule30PeriodTwoWidth13.iter_top Y nz (t-20*n)).1
  apply Nat.le_of_not_gt
  intro bad
  have f := r 0 (by omega)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le top (Nat.pow_le_pow_right (by decide) (by omega)))] at f
  exact absurd f (by decide +kernel)
#print axioms slope
end CountLift.Header.TenFilm
