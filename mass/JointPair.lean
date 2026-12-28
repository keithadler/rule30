import TailWindow
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80
namespace Endpoint
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096


/-- The row 182 ticks beyond an aligned endpoint has a prescribed 3800-bit head. -/
def Anchor (q Z : Nat) := Z >>> (q-1818) ∈ ends

theorem anchor {y t q b : Nat} (nz : y≠0) (late : 17100≤t)
    (width : q+1799=y.log2+t) (band : iter F t y >>> q=b) (tip : b∈tips) :
    Anchor q (iter F (t+182) y) := by
  have chk : EndpointBand.band.all (fun c => decide (c >>> 2000 ∉ tips) ||
     decide (iterR 182 c ∈ ends))=true := by decide +kernel
  have m := EndpointBand.ready.2 y nz t (q-2000) (by omega) (by omega)
  have e := List.all_eq_true.mp chk _ m
  rw [← Nat.shiftRight_add,show q-2000+2000=q by omega,band] at e
  simp only [Bool.or_eq_true,decide_eq_true_eq] at e
  unfold Anchor
  rw [iter_F_add,show q-1818=q-2000+182 by omega,iter_F_shiftRight]
  exact e.resolve_left (fun a => a tip)

def Complete (q b H Z : Nat) : Prop :=
  ∀ v∈words 158, ∃ Y, Locked q b Y ∧ trace Y 158=v ∧ iter F 182 Y=Z ∧
    ∃ h∈reps, ∀ w∈words 158, ∃ x, Row (q+1641) h 158 Y H x ∧ trace x 158=w

theorem forced {y t q b : Nat} (live : Immortal y) (late : 17100≤t)
    (even : t%2=0) (width : q+1799=y.log2+t) (band : iter F t y >>> q=b) (tip : b∈tips)
    (H : Nat) : Complete q b H (iter F (t+182) y) := by
  intro v mem
  obtain ⟨d,Z,lo,hi,e,s,ez,all⟩ := common live late even width band tip
  obtain ⟨u,a,l,_⟩ := fill_even (n:=d-158) (by omega) (by omega)
  obtain ⟨bv,lv⟩ := sound mem
  have len : (v++u).length=d := by rw [List.length_append,lv,l]; omega
  obtain ⟨Y,tr,m,locked⟩ := all _ len
  have glue {z x n : Nat} {p : Word} (b : Blocks p) (t : trace x n=p)
      (e : iter F n x=z) (live : Immortal z) : Immortal x := by
    intro H
    apply survivesTo_mono (show H≤n+(H+1) by omega)
    unfold SurvivesTo
    rw [trace_add,t,e]
    exact (OddDescent.glue _ b _ (live _) (by simp [trace])).1
  have sy := glue (Odd80.combine bv a) tr m s
  have first := trace_take Y 158 d (by omega)
  rw [tr,List.take_append,lv,Nat.sub_self,List.take_zero,List.append_nil,
    List.take_of_length_le (by omega : v.length≤158)] at first
  obtain ⟨h,head,lifted⟩ := lift (by omega) tip locked.1
  have eq : iter F 182 Y=iter F (t+182) y := by
    rw [show 182=d+(182-d) by omega,iter_F_add,m,ez,← iter_F_add]
    congr 1
    omega
  refine ⟨Y,locked,first.symm,eq,h,head,?_⟩
  intro w hw
  obtain ⟨b,lw⟩ := sound hw
  obtain ⟨x,⟨i,k,e,_⟩,f⟩ := realized (by omega) head lifted (by decide : 1≤1) (sy _) w b lw
  exact ⟨x,⟨i,k,e,glue b f e sy _⟩,f⟩

/-- All widths in the window may have exceptions, provided a single list
of N traces covers their complete anchors at N+1 widths. -/
def Covered (Q N H : Nat) (menu : Nat → Word) :=
  ∀ i, i≤N → ∀ b∈tips, ∀ Z, Anchor (Q+16*i) Z → Complete (Q+16*i) b H Z →
    ∃ k, k<N ∧ trace Z (Q+16*N-1808)=menu k

theorem uncovered {Q N H : Nat} (lo : 2000≤Q)
    {menu : Nat → Word} (cover : Covered Q N H menu) :
    ∃ i, i≤N ∧ ∀ b∈tips, ∀ Z, Anchor (Q+16*i) Z → ¬Complete (Q+16*i) b H Z := by
  obtain ⟨i,h,miss⟩ := outside (N:=N) (r:=Q-1818) (L:=Q+16*N-1808)
    (sep_ends N) (Nat.le_refl _) (by omega) menu
  refine ⟨i,h,?_⟩
  intro b tip Z a ok
  obtain ⟨k,hk,e⟩ := cover i h b tip Z a ok
  apply miss Z _ k hk e
  rw [show Q-1818+16*i=Q+16*i-1818 by omega]
  exact a
#print axioms forced
#print axioms uncovered
end Endpoint
