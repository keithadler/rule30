import WaveGeneral
import TenRewind
import InteriorOrbit
import ResetFork
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier MixedClock
namespace CountLift.Header.TenFilm
open Spatial Barrier
set_option maxHeartbeats 2500000

def weight (Y t : Nat) := max (2*(Y.log2+176)) (Y.log2+176+t)

theorem stretch {Y t k : Nat} (nz : Y≠0) (h : Ten (iter F t Y) k) :
    35*weight Y (t+k) ≤ 62*weight Y t := by
  unfold weight
  by_cases l : 20*((Y.log2+t+174)/175)≤t
  · have := slope nz l h
    omega
  obtain ⟨i,le,diff⟩ := MixedClock.distinguish (a:=t) (b:=t+10) nz (by omega)
  by_cases short : k≤i+10
  · omega
  have a := h i (by omega)
  have b := h (10+i) (by omega)
  rw [reading] at a
  rw [reading,←Nat.add_assoc,show (10+i)%10=i%10 by omega] at b
  exact False.elim (diff (a.trans b.symm))

theorem oneJump {Y : Nat} (nz : Y≠0) (n : Nat) :
    15*weight Y (age Y (n+1))≤28*weight Y (age Y n) := by
  unfold weight
  rw [age,evolve]
  by_cases early : 14*age Y n≤Y.log2
  · have := Pullback.rawEarly early
    omega
  have := Pullback.slope (t:=age Y n) nz (by omega)
  omega

theorem tenBlock {X : Nat} (ok : passes X) (short : departure X=6) : Ten X 10 := by
  have b := ok.2.2
  rw [short] at b
  have tr : trace X 16=block10++block6 := ((signature_iff X 0).mp b).2
  intro j lt
  have a := congrArg (fun w : List Bool => w[j]?) tr
  rw [List.getElem?_eq_getElem (by rw [trace_length];omega),trace_getElem _ _ _ (by omega)] at a
  have check : ∀ i : Fin 10, (block10++block6)[i.val]?=some (decide (i.val%10≠0)) := by decide +kernel
  exact Option.some.inj (a.trans (check ⟨j,lt⟩))

theorem append {X k : Nat} (a : Ten X k) (dv : k%10=0)
    (b : Ten (iter F k X) 10) : Ten X (k+10) := by
  intro i hi
  by_cases l : i<k
  · exact a _ l
  have h := b (i-k) (by omega)
  rwa [reading,Nat.add_sub_of_le (by omega : k≤i),show (i-k)%10=i%10 by omega] at h

def immediate (Y n : Nat) := departure (Spatial.orbit Y n)=6
instance (Y n : Nat) : Decidable (immediate Y n) := by unfold immediate;infer_instance

/-- Count jumps having a nonempty run of sixes before the ten. -/
def changes (Y : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if immediate Y n then changes Y n else changes Y n+1

def anchor (Y : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if immediate Y n then anchor Y n else age Y (n+1)

def Good (Y n : Nat) := ∀ i, i<n → Interior.valid (Spatial.orbit Y i)

theorem suffix {Y n : Nat} (ok : Good Y n) :
    anchor Y n≤age Y n ∧ (age Y n-anchor Y n)%10=0 ∧
    Ten (iter F (anchor Y n) Y) (age Y n-anchor Y n) := by
  induction n with
  | zero => exact ⟨Nat.le_refl _,rfl,by intro j hj;change j<0 at hj;omega⟩
  | succ n ih =>
    obtain ⟨le,dv,h⟩ := ih (fun i l => ok i (by omega))
    rw [anchor]
    split
    · rename_i e
      have ten := tenBlock ((Interior.exactTest _).mp (ok n (by omega))) e
      unfold immediate at e
      rw [age,e,show age Y n+(6+4)-anchor Y n=age Y n-anchor Y n+10 by omega]
      refine ⟨by omega,by omega,append h dv ?_⟩
      rw [← iter_F_add,Nat.add_sub_of_le le,← evolve]
      exact ten
    · exact ⟨Nat.le_refl _,by omega,by intro j hj;omega⟩

theorem trailing {Y n : Nat} (nz : Y≠0) (ok : Good Y n) :
    35*weight Y (age Y n)≤62*weight Y (anchor Y n) := by
  obtain ⟨le,_,h⟩ := suffix ok
  have r := stretch nz h
  rwa [Nat.add_sub_of_le le] at r
#print axioms trailing
end CountLift.Header.TenFilm
