import AltLap
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier MixedClock Rule30PeriodicThreeFive
namespace CountLift.Header.AltFilm
set_option maxRecDepth 30000
set_option maxHeartbeats 13200000


theorem rewind {Y t k : Nat} (h : Pattern (iter F t Y) k) (n : Nat) (le : 32*n≤t) :
    Match (iter F (t-32*n) Y) (40+325*n) 1 0 (k+32*n) := by
  induction n with
  | zero =>
    simp only [Nat.mul_zero,Nat.sub_zero,Nat.add_zero]
    intro i hi
    rw [carrierAt h hi (by omega)]
    unfold cell row
    rw [show (40+i+286)%325=(1+i)%325 by omega]
  | succ n ih =>
    have p := ih (by omega)
    rw [show t-32*n=t-32*(n+1)+32 by omega,iter_F_add] at p
    rw [show 40+325*(n+1)=40+325*n+325 by omega,show k+32*(n+1)=k+32*n+32 by omega]
    exact lap (by omega) p

def picks : Array (Nat × Nat) := #[
(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 3), (1, 3),
(1, 3), (1, 5), (1, 5), (1, 6), (1, 7), (1, 9), (1, 9), (1, 10), (1, 12), (1, 12),
(1, 13), (1, 15), (1, 15), (1, 16), (1, 17), (1, 19), (1, 19), (1, 20), (1, 21), (1, 25),
(1, 25), (1, 25), (1, 25), (1, 26), (1, 29), (1, 29), (1, 29), (1, 30), (1, 31), (1, 32),
(1, 33), (1, 35), (1, 35), (1, 37), (1, 37), (1, 38), (1, 40), (1, 40), (1, 41), (1, 43),
(1, 43), (8, 0), (8, 0), (8, 0), (8, 0), (8, 0), (8, 0), (8, 0), (8, 0), (8, 0),
(8, 0), (8, 0), (8, 0), (8, 0), (8, 0), (8, 0), (8, 1), (8, 3), (8, 3), (8, 4),
(8, 6), (8, 6), (8, 8), (8, 8), (8, 9), (8, 10), (8, 11), (8, 15), (8, 15), (8, 15),
(8, 15), (8, 16), (8, 17), (8, 19), (8, 19), (8, 20), (8, 23), (8, 23), (8, 23), (8, 24),
(8, 26), (8, 26), (8, 27), (8, 31), (8, 31), (8, 31), (8, 31), (8, 32), (8, 33), (8, 36),
(8, 36), (8, 36), (8, 38), (8, 38), (8, 40), (8, 40), (8, 42), (8, 42), (8, 44), (8, 44),
(8, 46), (8, 46), (12, 0), (12, 0), (12, 0), (12, 0), (12, 0), (12, 0), (12, 0), (12, 0),
(12, 1), (12, 3), (12, 3), (12, 4), (12, 6), (12, 6), (12, 7), (12, 8), (12, 12), (12, 12),
(12, 12), (12, 12), (12, 15), (12, 15), (12, 15), (12, 16), (12, 18), (12, 18), (12, 19), (12, 22),
(12, 22), (12, 22), (12, 23), (12, 24), (12, 27), (12, 27), (12, 27), (12, 28), (12, 29), (12, 31),
(12, 31), (12, 32), (12, 33), (12, 34), (12, 35), (12, 36), (12, 37), (12, 41), (12, 41), (12, 41),
(12, 41), (12, 42), (12, 45), (12, 45), (12, 45), (12, 46), (12, 47), (12, 48), (12, 49), (20, 0),
(20, 0), (20, 0), (20, 0), (20, 0), (20, 0), (20, 0), (20, 0), (20, 0), (20, 0), (20, 0),
(20, 0), (20, 0), (20, 0), (20, 0), (20, 0), (20, 1), (20, 2), (20, 9), (20, 9), (20, 9),
(20, 9), (20, 9), (20, 9), (20, 9), (20, 10), (20, 12), (20, 12), (20, 17), (20, 17), (20, 17),
(20, 17), (20, 17), (20, 18), (20, 19), (20, 22), (20, 22), (20, 22), (20, 23), (20, 26), (20, 26),
(20, 26), (20, 29), (20, 29), (20, 29), (20, 30), (20, 31), (20, 32), (20, 34), (20, 34), (20, 37),
(20, 37), (20, 37), (20, 38), (20, 41), (20, 41), (20, 41), (20, 42), (20, 44), (20, 44), (20, 49),
(20, 49), (20, 49), (20, 49), (20, 49), (24, 0), (24, 0), (24, 0), (24, 0), (24, 0), (24, 0),
(24, 0), (24, 0), (24, 1), (24, 2), (24, 4), (24, 4), (24, 5), (24, 7), (24, 7), (24, 8),
(24, 11), (24, 11), (24, 11), (24, 12), (24, 14), (24, 14), (24, 15), (24, 16), (24, 18), (24, 18),
(24, 19), (24, 20), (24, 21), (24, 22), (24, 23), (24, 24), (24, 25), (24, 27), (24, 27), (24, 28),
(24, 30), (24, 30), (24, 32), (24, 32), (24, 38), (24, 38), (24, 38), (24, 38), (24, 38), (24, 38),
(24, 39), (24, 42), (24, 42), (24, 42), (24, 43), (24, 44), (24, 45), (24, 46), (27, 0), (27, 0),
(27, 0), (27, 0), (27, 0), (27, 0), (27, 0), (27, 5), (27, 5), (27, 5), (27, 5), (27, 5),
(27, 6), (27, 7), (27, 12), (27, 12), (27, 12), (27, 12), (27, 12), (27, 15), (27, 15), (27, 15),
(27, 17), (27, 17), (27, 21), (27, 21), (27, 21), (27, 21), (27, 23), (27, 23), (27, 27), (27, 27),
(27, 27), (27, 27), (27, 28), (31, 0), (31, 0), (31, 0), (31, 0), (31, 0), (31, 0), (31, 0),
(31, 0), (31, 0), (31, 2), (31, 2), (31, 3), (31, 5), (31, 5), (31, 6), (31, 9), (31, 9),
(31, 9), (31, 10), (31, 11), (31, 13), (31, 13), (31, 14), (31, 15), (31, 16), (31, 17), (31, 22),
(31, 22), (31, 22), (31, 22), (31, 22), (31, 24), (31, 24), (31, 29)]

def offset : Nat → Nat
  | 1 => 7
  | 8 => 58
  | 12 => 108
  | 20 => 165
  | 24 => 218
  | 27 => 268
  | 31 => 301
  | _ => 0

def allowed (s : Nat) := s=1 ∨ s=8 ∨ s=12 ∨ s=20 ∨ s=24 ∨ s=27 ∨ s=31
instance (s : Nat) : Decidable (allowed s) := by unfold allowed;infer_instance

theorem certificate : ∀ u : Fin 357,
    let (s,i) := picks[u.val]!
    allowed s ∧ u.val+40<40+offset s+s+i ∧ cell (1+offset s+i) (32-s)=true ∧
    357*(40+offset s+i)≤293*(u.val+40)+357*s+5800 := by decide +kernel

theorem partialLap {X a b s : Nat} (pos : 0<a) (ok : allowed s)
    (h : Match (iter F 32 X) a 1 0 b) :
    Match (iter F (32-s) X) (a+offset s) (1+offset s) (32-s) (b+s) := by
  have h0 : Match (iter F 32 X) a 1 32 b := by
    intro i hi
    rw [h i hi]
    rfl
  have h1 := back (X:=iter F 31 X) (s:=7) (t:=31) (p:=1) (a:=a+0) (b:=b+0) (by omega) (by decide +kernel) h0
  have h2 := back (X:=iter F 30 X) (s:=5) (t:=30) (p:=8) (a:=a+7) (b:=b+1) (by omega) (by decide +kernel) h1
  have h3 := back (X:=iter F 29 X) (s:=10) (t:=29) (p:=13) (a:=a+12) (b:=b+2) (by omega) (by decide +kernel) h2
  have h4 := back (X:=iter F 28 X) (s:=10) (t:=28) (p:=23) (a:=a+22) (b:=b+3) (by omega) (by decide +kernel) h3
  have h5 := back (X:=iter F 27 X) (s:=6) (t:=27) (p:=33) (a:=a+32) (b:=b+4) (by omega) (by decide +kernel) h4
  have h6 := back (X:=iter F 26 X) (s:=6) (t:=26) (p:=39) (a:=a+38) (b:=b+5) (by omega) (by decide +kernel) h5
  have h7 := back (X:=iter F 25 X) (s:=4) (t:=25) (p:=45) (a:=a+44) (b:=b+6) (by omega) (by decide +kernel) h6
  have h8 := back (X:=iter F 24 X) (s:=10) (t:=24) (p:=49) (a:=a+48) (b:=b+7) (by omega) (by decide +kernel) h7
  have h9 := back (X:=iter F 23 X) (s:=8) (t:=23) (p:=59) (a:=a+58) (b:=b+8) (by omega) (by decide +kernel) h8
  have h10 := back (X:=iter F 22 X) (s:=5) (t:=22) (p:=67) (a:=a+66) (b:=b+9) (by omega) (by decide +kernel) h9
  have h11 := back (X:=iter F 21 X) (s:=26) (t:=21) (p:=72) (a:=a+71) (b:=b+10) (by omega) (by decide +kernel) h10
  have h12 := back (X:=iter F 20 X) (s:=11) (t:=20) (p:=98) (a:=a+97) (b:=b+11) (by omega) (by decide +kernel) h11
  have h13 := back (X:=iter F 19 X) (s:=14) (t:=19) (p:=109) (a:=a+108) (b:=b+12) (by omega) (by decide +kernel) h12
  have h14 := back (X:=iter F 18 X) (s:=7) (t:=18) (p:=123) (a:=a+122) (b:=b+13) (by omega) (by decide +kernel) h13
  have h15 := back (X:=iter F 17 X) (s:=7) (t:=17) (p:=130) (a:=a+129) (b:=b+14) (by omega) (by decide +kernel) h14
  have h16 := back (X:=iter F 16 X) (s:=7) (t:=16) (p:=137) (a:=a+136) (b:=b+15) (by omega) (by decide +kernel) h15
  have h17 := back (X:=iter F 15 X) (s:=6) (t:=15) (p:=144) (a:=a+143) (b:=b+16) (by omega) (by decide +kernel) h16
  have h18 := back (X:=iter F 14 X) (s:=7) (t:=14) (p:=150) (a:=a+149) (b:=b+17) (by omega) (by decide +kernel) h17
  have h19 := back (X:=iter F 13 X) (s:=5) (t:=13) (p:=157) (a:=a+156) (b:=b+18) (by omega) (by decide +kernel) h18
  have h20 := back (X:=iter F 12 X) (s:=4) (t:=12) (p:=162) (a:=a+161) (b:=b+19) (by omega) (by decide +kernel) h19
  have h21 := back (X:=iter F 11 X) (s:=14) (t:=11) (p:=166) (a:=a+165) (b:=b+20) (by omega) (by decide +kernel) h20
  have h22 := back (X:=iter F 10 X) (s:=20) (t:=10) (p:=180) (a:=a+179) (b:=b+21) (by omega) (by decide +kernel) h21
  have h23 := back (X:=iter F 9 X) (s:=4) (t:=9) (p:=200) (a:=a+199) (b:=b+22) (by omega) (by decide +kernel) h22
  have h24 := back (X:=iter F 8 X) (s:=15) (t:=8) (p:=204) (a:=a+203) (b:=b+23) (by omega) (by decide +kernel) h23
  have h25 := back (X:=iter F 7 X) (s:=32) (t:=7) (p:=219) (a:=a+218) (b:=b+24) (by omega) (by decide +kernel) h24
  have h26 := back (X:=iter F 6 X) (s:=13) (t:=6) (p:=251) (a:=a+250) (b:=b+25) (by omega) (by decide +kernel) h25
  have h27 := back (X:=iter F 5 X) (s:=5) (t:=5) (p:=264) (a:=a+263) (b:=b+26) (by omega) (by decide +kernel) h26
  have h28 := back (X:=iter F 4 X) (s:=14) (t:=4) (p:=269) (a:=a+268) (b:=b+27) (by omega) (by decide +kernel) h27
  have h29 := back (X:=iter F 3 X) (s:=5) (t:=3) (p:=283) (a:=a+282) (b:=b+28) (by omega) (by decide +kernel) h28
  have h30 := back (X:=iter F 2 X) (s:=8) (t:=2) (p:=288) (a:=a+287) (b:=b+29) (by omega) (by decide +kernel) h29
  have h31 := back (X:=iter F 1 X) (s:=6) (t:=1) (p:=296) (a:=a+295) (b:=b+30) (by omega) (by decide +kernel) h30
  rcases ok with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h1
  · exact h8
  · exact h12
  · exact h20
  · exact h24
  · exact h27
  · exact h31

theorem slope {Y t k : Nat} (nz : Y≠0) (wide : 40≤Y.log2+t)
    (late : 32*((Y.log2+t-40)/357)+32≤t) (h : Pattern (iter F t Y) k) :
    357*k≤293*(Y.log2+t)+5800 := by
  let n := (Y.log2+t-40)/357
  let u : Fin 357 := ⟨(Y.log2+t-40)%357,by omega⟩
  have eq : Y.log2+t=357*n+40+u.val := by unfold n u;dsimp;omega
  have l : 32*n+32≤t := late
  have ch := certificate u
  cases e : picks[u.val]! with
  | mk s i =>
    rw [e] at ch
    obtain ⟨ok,le,live,cap⟩ := ch
    have sl : s≤32 := by unfold allowed at ok;omega
    have r := rewind h n (by omega)
    rw [show t-32*n=t-32*n-32+32 by omega,iter_F_add] at r
    have p := partialLap (by omega) ok r
    rw [←iter_F_add,show t-32*n-32+(32-s)=t-32*n-s by omega] at p
    apply Nat.le_of_not_gt
    intro bad
    have f := p i (by omega)
    have top := (Rule30PeriodTwoWidth13.iter_top Y nz (t-32*n-s)).1
    rw [live,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le top
      (Nat.pow_le_pow_right (by decide) (by omega)))] at f
    exact Bool.false_ne_true f
#print axioms slope
end CountLift.Header.AltFilm
