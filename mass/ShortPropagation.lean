import ShortChain
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Frame80 MixedClock Adjacent Rule30LateTwins HeadBand FiniteRun
namespace ResetCount
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def Cluster (i h H R : Nat) := ∃ d Y, 90≤d ∧ d≤98 ∧ d%2=0 ∧ Y.testBit 0=false ∧
    Packed i h d Y (H-d) ∧ iter F (98-d) Y=R ∧ R >>> (i+98-1199) ∈ History.s1200

theorem propagate {i h x H : Nat} (wide : 1209≤i) (head : h∈reps)
    (top : x >>> (i-99)=h) (settled : Settled i x) (time : 109≤H)
    (u : Nat) (live : SurvivesTo x (8*u+8+H)) :
    Cluster (i+8*u+8) h H (iter F (8*u+106) x) := by
  let y := iter F (8*u) x
  have hy : y >>> (i+8*u-99)=h := by
    unfold y
    rw [show i+8*u-99=i-99+8*u by omega,iter_F_shiftRight,top,turn head]
  have sy : Settled (i+8*u) y := by
    unfold Settled y
    rw [← iter_F_add,Nat.add_comm (8*u),iter_F_add,
      show i+8*u+98-1199=i+98-1199+8*u by omega,iter_F_shiftRight]
    exact History.stays settled _
  obtain ⟨j,l,z,_⟩ := survivesTo_exists_reset_in_five_even_steps x (4*u+49) 1 (by decide)
    (survivesTo_mono (by omega) live)
  let d := 90+2*j
  have range : 90≤d ∧ d≤98 ∧ d%2=0 := by unfold d; omega
  have s := (survivesTo_shift_at_even_zero x (4*u+49+j) (H-d)
    (by rwa [show 2*(4*u+49+j)+(H-d)=8*u+8+H by unfold d; omega]) z).1
  rw [show 2*(4*u+49+j)=8*u+(8+d) by unfold d; omega,iter_F_add] at z s
  refine ⟨d,iter F (8+d) y,range.1,range.2.1,range.2.2,z,
    pack (by omega) head (shortLift (by omega) head hy sy range.1 range.2.1)
      (by omega) s (by omega),?_,?_⟩
  · unfold y
    rw [← iter_F_add,← iter_F_add,show 8*u+(8+d+(98-d))=8*u+106 by omega]
  rw [show 8*u+106=98+(8*u+8) by omega,iter_F_add,
    show i+8*u+8+98-1199=i+98-1199+(8*u+8) by omega,iter_F_shiftRight]
  exact History.stays settled _

theorem size {d : Nat} (lo : 90≤d) (hi : d≤98) (even : d%2=0) : 750≤tally d := by
  rw [counts _ (by omega)]
  rcases (show d=90 ∨ d=92 ∨ d=94 ∨ d=96 ∨ d=98 by omega) with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

def Crowd (i h H R : Nat) := ∃ n, 750≤n ∧ Batch (fun x =>
  x.log2=i ∧ x >>> (i-99)=h ∧ SurvivesTo x H ∧ Settled i x ∧ iter F 98 x=R) n

theorem crowd {i h H R : Nat} (time : 109≤H) (c : Cluster i h H R) : Crowd i h H R := by
  obtain ⟨d,Y,lo,hi,even,_,⟨⟨xs,nd,l,p⟩,_⟩,eq,band⟩ := c
  refine ⟨_,size lo hi even,xs,nd,l,?_⟩
  intro x m
  obtain ⟨a,b,e,s⟩ := p x m
  have f : iter F 98 x=R := by
    rw [show 98=d+(98-d) by omega,iter_F_add,e,eq]
  exact ⟨a,b,by rwa [Nat.add_sub_of_le (by omega : d≤H)] at s,by unfold Settled; rwa [f],f⟩

theorem chain {i j q h N H : Nat} (wide : 1209≤i) (head : h∈reps)
    (live : Common i j q h N H) :
    ∃ R, ∀ u, 8*u+117≤H → Crowd (i+8*u+8) h (H-(8*u+8)) (iter F (8*u+8) R) := by
  obtain ⟨R,pairs⟩ := live
  obtain ⟨x,_,fx,_,_,settled,_,mx,_⟩ := pairs 0 (by omega) code (by decide +kernel)
  refine ⟨R,?_⟩
  intro u time
  have e : iter F (8*u+8) R=iter F (8*u+106) x := by
    change iter F 98 x=R at mx
    rw [← mx,← iter_F_add,show 98+(8*u+8)=8*u+106 by omega]
  rw [e]
  exact crowd (by omega) (propagate wide head fx.2.2.1 settled (by omega) u
    (by rw [Nat.add_sub_of_le (by omega : 8*u+8≤H)];exact fx.2.2.2.2))
#print axioms chain
end ResetCount
