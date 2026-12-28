import AfterFifth
import PiecewiseClock
import BoundedTens
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier Endpoint Adjacent Frame80 MixedClock
namespace Continuation
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

/-- Time A is relative to the 4860-bit marker, after the 24-tick transition. -/
def Hit (V A S : Nat) := ∃ j, 24+A≤j ∧ j+6<24+A+8+S ∧
  readBit V j=false ∧ gap V j=10 ∧ readBit V (j+10)=false

theorem window {r b V A m : Nat} (tip : b∈tips) (g : Gate r b V) (even : A%2=0)
    (lo : run m+47≤r+A) (hi : r+A≤run m+62)
    (live : SurvivesTo V (24+A+run m+96)) : Hit V A (run m) := by
  obtain ⟨d,h,z,_⟩ := survivesTo_exists_reset_in_five_even_steps V ((24+A)/2) 1
    (by decide) (survivesTo_mono (by omega) live)
  let t := 2*((24+A)/2+d)
  have l : 24+A≤t ∧ t≤24+A+8 ∧ t%2=0 := by unfold t;omega
  have start : readBit V t=false := z
  have head := stable tip g t (by omega)
  have ok := survivesTo_shift_at_even_zero V (t/2) (run m+88) (survivesTo_mono (by omega) live)
  rw [show 2*(t/2)=t by omega] at ok
  have post := (ok start).1
  have miss : ∃ i, i<run m ∧ readBit (iter F t V) i≠Repeat84.clock i := by
    apply Classical.byContradiction
    intro no
    exact all_phases (m:=m) (by omega) (by omega) head
      (fun i lt => Classical.byContradiction (fun bad => no ⟨i,lt,bad⟩)) post
  obtain ⟨i,lt,u,e,_⟩ := FixedFifth.locate (survivesTo_mono (by omega) post) start miss
  rw [reading] at u
  unfold gap at e
  rw [reading,← Nat.add_assoc] at e
  have eq : gap V (t+i)=10 := e
  have finish := reset (survivesTo_mono (by omega) live) u
  rw [eq] at finish
  exact ⟨t+i,by omega,by omega,u,eq,finish⟩

theorem initial_hit {r b V m H : Nat} (tip : b∈tips) (g : Gate r b V)
    (lo : run m+47≤r) (hi : r≤run m+62) (live : SurvivesTo V (H+(24+run m+96))) :
    Hit V 0 (run m) :=
  window (r:=r) (A:=0) (m:=m) tip g rfl (by omega) (by omega) (survivesTo_mono (by omega) live)

theorem unbounded_starts {r b V : Nat} (tip : b∈tips) (g : Gate r b V) (M : Nat) :
    ∃ A m, M≤A ∧ M≤m ∧ A%2=0 ∧ run m+47≤r+A ∧ r+A≤run m+62 ∧
      (SurvivesTo V (24+A+run m+96) → Hit V A (run m)) := by
  let m := M+r+1
  have big : M+r≤run m := by
    unfold run m
    simp only [show (2:Nat)^88=309485009821345068724781056 by decide]
    omega
  let A := 2*((run m+48-r)/2)
  have e : M≤A ∧ A%2=0 ∧ run m+47≤r+A ∧ r+A≤run m+62 := by unfold A;omega
  exact ⟨A,m,e.1,by unfold m;omega,e.2.1,e.2.2.1,e.2.2.2,window tip g e.2.1 e.2.2.1 e.2.2.2⟩

def size (p m : Nat) := run (m+1)+47+(p+13)%16

theorem size_spec (p m : Nat) (hp : p<16) :
    m+363≤size p m ∧ size p m%16=p ∧ run (m+1)+47≤size p m ∧ size p m≤run (m+1)+62 := by
  unfold size run
  simp only [show (2:Nat)^88=309485009821345068724781056 by decide]
  omega

def Remaining (p m b H : Nat) := ∀ V, Gate (size p m) b V → Hit V 0 (run (m+1)) →
  ¬SurvivesTo V H

theorem remaining_iff : MassDiverges ↔ ∀ b∈tips, ∀ p, p<16 → ∀ M,
    ∃ m H, M≤m ∧ Remaining p m b H := by
  constructor
  · intro md b tip p hp M
    let r := size p M
    obtain ⟨H,ok⟩ := FiniteTransfer.stabilize ((b+1)*2^(r+2661+375))
    refine ⟨M,H,Nat.le_refl _,?_⟩
    intro V g _ live
    have l := size_spec p M hp
    have top := FixedFifth.head tip (automatic (by omega) tip g).2.1
    rw [Nat.shiftRight_eq_div_pow] at top
    have small : V<(b+1)*2^(r+2661+375) :=
      (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mp (by unfold r;rw [top];omega)
    obtain ⟨T,dead⟩ := finite_seeds_terminate_iff_mass_diverges.mpr md V
    exact dead (ok V small live T)
  intro tests
  apply Continuation.mass_iff.mpr
  intro b tip p hp M
  obtain ⟨m,H,l,test⟩ := tests b tip p hp M
  obtain ⟨big,res,lo,hi⟩ := size_spec p m hp
  refine ⟨size p m,H+(24+run (m+1)+96),by omega,res,?_⟩
  intro V g live
  exact test V g (initial_hit (H:=H) (m:=m+1) tip g lo hi live)
    (survivesTo_mono (by omega) live)
#print axioms window
#print axioms unbounded_starts
#print axioms remaining_iff
end Continuation
