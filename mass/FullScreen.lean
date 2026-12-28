import ShortPropagation
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Frame80 MixedClock Adjacent Rule30LateTwins FiniteRun FiniteTransfer
namespace ResetCount
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def Families (i h H : Nat) := ∃ D Y, 150≤D ∧ D≤158 ∧ D%2=0 ∧ Y.testBit 0=false ∧
    ∀ u, u≤3 → Packed (i+8*u) h (D-8*u) Y H

theorem finite {y k h i H : Nat} (wide : 99≤k) (nz : y≠0) (sz : y.log2=k)
    (top : y >>> (k-99)=h) (head : h∈reps) (late : k+7912≤i)
    (phase : i%8=k%8) (time : 1≤H) (live : SurvivesTo y (i-k+158+H)) :
    Families i h H := by
  let r := (i-k+150)/2
  obtain ⟨j,hj,z,s,_⟩ := survivesTo_exists_reset_in_five_even_steps y r H time
    (survivesTo_mono (by unfold r; omega) live)
  let D := 150+2*j
  let t := 2*(r+j)
  have eq : k+t=i+D := by unfold t r D; omega
  have range : 150≤D ∧ D≤158 ∧ D%2=0 := by unfold D; omega
  refine ⟨D,iter F t y,range.1,range.2.1,range.2.2,z,?_⟩
  intro u hu
  apply pack (by omega) head _ time s (by omega)
  intro w len
  obtain ⟨x,tr,m,high⟩ := ChainBand.prescribe (k:=i+8*u) (t:=t)
    nz (by omega) (by omega) (by omega) w len
  refine ⟨x,tr,m,high.trans ?_⟩
  rw [sz,show i+8*u-99=k-99+(i+8*u-k) by omega,iter_F_shiftRight,top,
    show i+8*u-k=8*((i+8*u-k)/8) by omega,turn head]

theorem force {y k h i H : Nat} (wide : 99≤k) (row : PhaseStep.Row k h y)
    (live : Immortal y) (head : h∈reps) (late : k+8062≤i)
    (phase : i%8=k%8) (time : 1≤H) : Families i h H := by
  exact finite wide (nonzero live) row.2.2.1 row.2.2.2.2 head (by omega) phase time (live _)

def Large (i h H : Nat) := ∃ D Y n, 150≤D ∧ D≤158 ∧ Y.testBit 0=false ∧
    154603≤n ∧ Batch (Row i h D Y H) n

theorem large {i h H : Nat} (all : Families i h H) : Large i h H := by
  obtain ⟨D,Y,l,r,e,z,p⟩ := all
  exact ⟨D,Y,_,l,r,z,(minimum l r e).1,(p 0 (by decide)).1⟩

theorem break_at {k j q h N i H : Nat} (wide : 99≤k) (head : h∈reps)
    (late : k+7912≤i) (phase : i%8=k%8) (time : 1≤H) (miss : ¬Large i h H) :
    ¬Common k j q h N (i-k+158+H) := by
  rintro ⟨_,pairs⟩
  obtain ⟨x,_,⟨nz,sz,top,_,s⟩,_⟩ := pairs 0 (by omega) code (by decide +kernel)
  exact miss (large (finite wide nz sz top head late phase time s))

theorem mass_iff : MassDiverges ↔ ∀ h∈reps, ∀ p, p<8 → ∀ M,
    ∃ i H, M≤i ∧ i%8=p ∧ 11≤H ∧ ¬Large i h H := by
  constructor
  · intro md h _ p hp M
    let i := 8*M+p
    obtain ⟨H,ok⟩ := stabilize (2^(i+1))
    refine ⟨i,H+11,by unfold i; omega,by unfold i; omega,by omega,?_⟩
    rintro ⟨D,Y,n,_,_,_,pos,xs,_,len,all⟩
    cases xs with
    | nil => simp at len; omega
    | cons x xs =>
      obtain ⟨k,_,_,s⟩ := all x (by simp)
      have live := ok x (by rw [← k]; exact Nat.lt_log2_self) (survivesTo_mono (by omega) s)
      obtain ⟨T,bad⟩ := finite_seeds_terminate_iff_mass_diverges.mpr md x
      exact bad (live T)
  intro test
  apply Classical.byContradiction
  intro bad
  obtain ⟨k,h,y,wide,head,res,_,live⟩ := frontier265.mp bad
  obtain ⟨i,H,late,phase,time,no⟩ := test h head (k%8) (by omega) (k+8062)
  exact no (large (force (by omega) res.1 live head late phase (by omega)))
#print axioms force
#print axioms mass_iff
end ResetCount
