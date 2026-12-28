import ResetSaturation
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Frame80 MixedClock Adjacent Rule30LateTwins HeadBand FiniteRun
namespace ResetCount
set_option maxHeartbeats 3000000

theorem shortLift {i h x d : Nat} (wide : 1209≤i) (head : h∈reps)
    (top : x >>> (i-99)=h) (settled : Settled i x) (lo : 90≤d) (hi : d≤98) :
    Lift (i+8) h d (iter F (8+d) x) := by
  intro w len
  have band : iter F (8+d) x >>> (i+8+d-1199) ∈ History.s1200 := by
    rw [show 8+d=98+(d-90) by omega,iter_F_add,
        show i+8+d-1199=i+98-1199+(d-90) by omega,iter_F_shiftRight]
    exact History.stays settled _
  obtain ⟨z,tr,m,mem⟩ := History.prescribeLate (k:=i+8) (by omega) lo (by omega) band w len
  have e := congrArg (fun y : Nat => y >>> (i+8-99+d)) m
  change iter F d z >>> (i+8-99+d) = iter F (8+d) x >>> (i+8-99+d) at e
  rw [iter_F_shiftRight,show i+8-99+d=i-99+(8+d) by omega,iter_F_shiftRight,top,
      iterR_add,show iterR 8 h=h from turn head 1] at e
  have undo := congrArg (iterR (104-d)) e
  rw [← iterR_add,← iterR_add,show d+(104-d)=8*13 by omega,turn head] at undo
  have chk : s100.all (fun a => decide (iterR (8*13) a=a)) = true := by decide +kernel
  rw [of_decide_eq_true (List.all_eq_true.mp chk _ mem)] at undo
  exact ⟨z,tr,m,undo⟩

def Short (i h H : Nat) := ∃ d Y, 90≤d ∧ d≤98 ∧ d%2=0 ∧ Y.testBit 0=false ∧
    Packed (i+8) h d Y H

theorem short {i h x H : Nat} (wide : 1209≤i) (head : h∈reps)
    (top : x >>> (i-99)=h) (settled : Settled i x) (time : 1≤H)
    (live : SurvivesTo x (106+H)) : Short i h H := by
  obtain ⟨j,l,z,s,_⟩ := survivesTo_exists_reset_in_five_even_steps x 49 H time live
  let d := 90+2*j
  rw [show 2*(49+j)=8+d by unfold d; omega] at z s
  have range : 90≤d ∧ d≤98 ∧ d%2=0 := by unfold d; omega
  exact ⟨d,_,range.1,range.2.1,range.2.2,z,pack (by omega) head
    (shortLift wide head top settled range.1 range.2.1) time s (by omega)⟩

theorem break_short {i j h q N H : Nat} (wide : 1209≤i) (head : h∈reps)
    (time : 1≤H) (missing : ¬Short i h H) : ¬Common i j q h N (106+H) := by
  rintro ⟨_,pairs⟩
  obtain ⟨x,_,fx,_,_,settled,_⟩ := pairs 0 (by omega) code (by decide +kernel)
  exact missing (short wide head fx.2.2.1 settled time fx.2.2.2.2)
#print axioms break_short
end ResetCount
