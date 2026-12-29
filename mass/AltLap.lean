import AltFilm
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier MixedClock Rule30PeriodicThreeFive
namespace CountLift.Header.AltFilm
set_option maxRecDepth 30000
set_option maxHeartbeats 13200000

/-- Each step pulls the right endpoint one cell farther out. The left
endpoint moves by the indicated synchronization delay. -/
theorem lap {X a b : Nat} (pos : 0<a) (h : Match (iter F 32 X) a 1 0 b) :
    Match X (a+325) 1 0 (b+32) := by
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
  have h32 := back (X:=iter F 0 X) (s:=24) (t:=0) (p:=302) (a:=a+301) (b:=b+31) (by omega) (by decide +kernel) h31
  intro i hi
  have e := h32 i hi
  change X.testBit (a+325+i)=cell (326+i) 0 at e
  rw [e]
  unfold cell row
  rw [show (326+i)%325=(1+i)%325 by omega]
#print axioms lap
end CountLift.Header.AltFilm
