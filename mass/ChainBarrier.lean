import FiniteChain
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Frame80 MixedClock Adjacent
namespace FiniteRun
set_option maxHeartbeats 2000000

theorem long_run {tail : List Bool} (n : Nat) : tail.length≤(run tail n).length := by
  induction n with
  | zero => simp only [run,List.length_append]; omega
  | succ n ih => rw [run,List.length_append];omega

/-- For any length all the pairs and all twelve suffixes are realized
simultaneously over one forward orbit, with separation sixteen. -/
theorem build {i h N H : Nat} (head : h∈reps) (minWidth : 1209≤i)
    (wide : max H 124+8*N+1032≤i) :
    ∃ Y, Orbit i h N Y ∧ Realized i h N H Y := by
  obtain ⟨tail,ht,lt,_⟩ := fill_even (n:=2*i) (by omega) (by omega)
  let w := run tail N++[false]
  let L := i+delay N-1199
  have rg := delay_range N
  have len : L≤w.length := by
    have := long_run (tail:=tail) N
    unfold L w
    rw [List.length_append]
    omega
  obtain ⟨Y,orbit,eq⟩ := make (i:=i) (n:=N) head (by omega) w len
  have accepted : accept w=true :=
    (OddDescent.glue _ (legal ht N) [false] (by decide) (by decide)).1
  have ok : SurvivesTo Y L := by
    have good : SurvivesTo (seedOfTrace w) w.length := by
      unfold SurvivesTo
      rw [(seedOfTrace_spec w).2,accepted]
    have part := survivesTo_mono len good
    unfold SurvivesTo at part ⊢
    rw [← trace_take _ _ _ len,(seedOfTrace_spec w).2] at part
    rwa [eq]
  exact ⟨Y,orbit,realize head (by omega) orbit eq ok (by omega)⟩

theorem construction {i h N H : Nat} (head : h∈reps) (wide : H+8*N+1209≤i) :
    ∃ Y, Orbit i h N Y ∧ Realized i h N H Y := build head (by omega) (by omega)

/-- The smaller lag eight cannot do this. The constructed pairs at lag
sixteen really do coalesce at the standard tick 98 of the second row. -/
theorem merge16 {i h N H Y : Nat} (e : Realized i h N H Y)
    (u : Nat) (le : u≤N) (v : Nat) (mem : v∈Odd80.codes) :
    ∃ x z, FrameTo (i+8*u) h v x H ∧ FrameTo (i+16+8*u) h v z H ∧
      SplitAt x z (100+8*(N-u)) ∧ iter F 114 x=iter F 98 z := by
  obtain ⟨x,z,fx,fz,d,mx,mz⟩ := e u le v mem
  have weaken {k x : Nat} (f : FrameTo k h v x (horizon H (N-u))) : FrameTo k h v x H :=
    ⟨f.1,f.2.1,f.2.2.1,f.2.2.2.1,survivesTo_mono (by unfold horizon; omega) f.2.2.2.2⟩
  refine ⟨x,z,weaken fx,weaken fz,d,?_⟩
  have := delay_range N
  rw [show 114=98+16 by decide,iter_F_add,mx,← iter_F_add,mz,
    show 8*u+98-delay N+16=8*u+114-delay N by omega]

theorem barrier {s N H h : Nat} (head : h∈reps) (sc : BlockChain s N H h) :
    ceiling s N < H+16*N+1225 := by
  apply Classical.byContradiction
  intro bad
  let i := ceiling s N-16-8*N
  have pos : 0<2^(depth N) := Nat.pow_pos (by decide)
  have l : s≤i := by unfold i ceiling depth; omega
  obtain ⟨Y,_,all⟩ := construction (i:=i) (N:=N) (H:=H) head (by unfold i;omega)
  obtain ⟨u,hi,v,mem,ban⟩ := sc i (i+16) 100 l (by omega) (by unfold i;omega)
      (by omega) (by omega) (by decide) (by decide) (by decide)
  obtain ⟨x,z,fx,fz,d,_⟩ := merge16 all u hi v mem
  exact ban x z fx fz d

theorem sparse_barrier {s N H h : Nat} (head : h∈reps) (sc : MixedClock.Block 0 s N H h) :
    4*s+2*radius 0 N < H+16*N+1225 := by
  apply Classical.byContradiction
  intro bad
  let i := 4*s+2*radius 0 N-16-8*N
  have pos : 16≤radius 0 N := by
    have := index_bound 0 0 0 (8*N+3)
    unfold radius
    omega
  have l : s≤i := by unfold i;omega
  obtain ⟨Y,_,all⟩ := construction (i:=i) (N:=N) (H:=H) head (by unfold i;omega)
  obtain ⟨u,hi,v,mem,ban⟩ := sc i (i+16) 100 l (by omega) (by unfold i;omega)
      (by omega) (by omega) (by decide) (by decide) (by decide)
  obtain ⟨x,z,fx,fz,d,_⟩ := merge16 all u hi v mem
  have accept0 {x : Nat} (ok : SurvivesTo x H) : ¬Reject x 0 H := by
    rintro (no|⟨t,_,_,_,a,_⟩)
    · exact no ok
    have := sizeGap x t
    omega
  exact ban x z fx fz (accept0 fx.2.2.2.2) (accept0 fz.2.2.2.2) d
#print axioms construction
#print axioms barrier
#print axioms sparse_barrier
end FiniteRun
