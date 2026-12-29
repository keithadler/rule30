import AltSlope
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier MixedClock Rule30PeriodicThreeFive
namespace CountLift.Header.AltFilm
set_option maxHeartbeats 240000

def weight (Y t : Nat) := max (2*(Y.log2+64)) (Y.log2+64+t)

theorem duration {Y t k : Nat} (nz : Y≠0) (h : Pattern (iter F t Y) k) :
    357*weight Y (t+k)≤650*weight Y t := by
  unfold weight
  by_cases l : 40≤Y.log2+t ∧ 32*((Y.log2+t-40)/357)+32≤t
  · have := slope nz l.1 l.2 h
    omega
  obtain ⟨i,le,diff⟩ := MixedClock.distinguish (a:=t) (b:=t+16) nz (by omega)
  by_cases short : k≤i+16
  · omega
  have a := h i (by omega)
  have b := h (16+i) (by omega)
  rw [reading] at a
  rw [reading,←Nat.add_assoc] at b
  exact diff (a.trans ((show boundary i=boundary (16+i) by
    unfold boundary;rw [show (16+i)%16=i%16 by omega]).trans b.symm)) |>.elim

def phase (g : Nat) := if g=6 then 0 else 6
def follows (Y a b : Nat) :=
  ∀ i, a+i<b → readBit Y (a+i)=boundary (phase (gap Y a)+i)

theorem cost {Y a b : Nat} (nz : Y≠0) (le : a≤b) (h : follows Y a b) :
    357*weight Y b≤650*weight Y a := by
  by_cases g : gap Y a=6
  · have p : Pattern (iter F a Y) (b-a) := by
      intro i l
      rw [reading,h _ (by omega),phase,ite_eq_left g,Nat.zero_add]
    have x := duration nz p
    rwa [Nat.add_sub_of_le le] at x
  by_cases small : b≤a+10
  · unfold weight;omega
  have p : Pattern (iter F (a+10) Y) (b-(a+10)) := by
    intro i l
    rw [reading,Nat.add_assoc,h _ (by omega),phase,ite_eq_right g,boundary,boundary,
      show (6+(10+i))%16=i%16 by omega]
  unfold weight
  by_cases l : 40≤Y.log2+(a+10) ∧ 32*((Y.log2+(a+10)-40)/357)+32≤a+10
  · have := slope nz l.1 l.2 p
    omega
  obtain ⟨i,hi,diff⟩ := MixedClock.distinguish (a:=a) (b:=a+16) nz (by omega)
  by_cases sh : b≤a+16+i
  · omega
  apply False.elim
  apply diff
  rw [Nat.add_assoc,h i (by omega),h (16+i) (by omega)]
  unfold boundary
  rw [show (phase (gap Y a)+(16+i))%16=(phase (gap Y a)+i)%16 by omega]

theorem block {Y t : Nat} (z : readBit Y t=false) (live : SurvivesTo Y (t+11)) :
    follows Y t (advance Y t) := by
  intro i l
  unfold advance at l
  rw [gap_spec live z _ (by omega)]
  have tab : ∀ g : Fin 11, ∀ j : Fin 10, (g.val=6 ∨ g.val=10) → j.val<g.val →
      decide (0<j.val ∧ j.val<g.val)=boundary (phase g.val+j.val) := by decide +kernel
  have g := sizeGap Y t
  exact tab ⟨gap Y t,by omega⟩ ⟨i,by omega⟩ g (by omega : i<gap Y t)

end CountLift.Header.AltFilm
