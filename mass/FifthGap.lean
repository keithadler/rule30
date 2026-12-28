import SixFloor
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint WaveReturn Repeat84
open FiniteTransfer
namespace SixMerge
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

/-- The 208-tick merge is phase aligned, so the locked head survives the merge. -/
theorem returns_head {q b U : Nat} (s : Six q b U) (tip : b∈tips) :
    Locked (q+208+135) b U := by
  obtain ⟨x,h,_,e⟩ := s false 0
  have deep := h.2
  rw [Nat.add_sub_cancel] at deep
  have period : deepTips.all (fun c => decide (iterR 208 c=c))=true := by decide +kernel
  have p := of_decide_eq_true (List.all_eq_true.mp period _ deep)
  rw [← e]
  constructor
  · rw [show q+208+135=q+135+16*13 by omega,iter_F_shiftRight,h.1]
    exact Endpoint.cycle tip 13
  rw [Nat.add_sub_cancel,iter_F_shiftRight,p]
  exact deep

theorem after_four {m q b U : Nat} (lo : WaveReturn.start m≤q+208) (hi : q+208≤WaveReturn.start m+71)
    (tip : b∈tips) (s : Six q b U) (same : ∀ i, i<WaveReturn.start m → readBit U i=clock i) :
    ¬SurvivesTo U (WaveReturn.start m+85) := by
  have deep := (returns_head s tip).2
  rw [Nat.add_sub_cancel] at deep
  exact WaveReturn.mixed lo hi (List.mem_append.mpr (.inr deep)) same

theorem fifth {m q b U : Nat} (lo : WaveReturn.start m≤q+208) (hi : q+208≤WaveReturn.start m+71)
    (tip : b∈tips) (s : Six q b U) (live : Immortal U) : FirstTen.NextTen U (WaveReturn.start m) := by
  apply FirstTen.second live (startZero (by decide : 0<1) (live 1))
  apply Classical.byContradiction
  intro no
  exact after_four lo hi tip s
    (fun i l => Classical.byContradiction (fun e => no ⟨i,l,e⟩)) (live _)

def target (p m : Nat) := WaveReturn.start (m+1)+56+(p+4)%16-208

theorem target_spec (p m : Nat) (hp : p<16) :
    m≤target p m ∧ target p m%16=p ∧
    WaveReturn.start (m+1)+56≤target p m+208 ∧ target p m+208≤WaveReturn.start (m+1)+71 := by
  unfold target WaveReturn.start
  simp only [show (2:Nat)^85=38685626227668133590597632 by decide]
  omega

def Excluded (p m b H : Nat) := ∀ U, Six (target p m) b U →
  FirstTen.NextTen U (WaveReturn.start (m+1)) → ¬SurvivesTo U H

theorem fifth_iff : MassDiverges ↔ ∀ b∈tips, ∀ p, p<16 → ∀ M,
    ∃ m H, M≤m ∧ Excluded p m b H := by
  constructor
  · intro md b _ p _ M
    let q := target p M
    obtain ⟨H,ok⟩ := stabilize ((b+1)*2^(q+135))
    refine ⟨M,H+1,Nat.le_refl _,?_⟩
    intro U six _ s
    obtain ⟨y,band,tr,eq⟩ := six false 0
    have top := band.1
    rw [Nat.shiftRight_eq_div_pow] at top
    have small : y<(b+1)*2^(q+135) :=
      (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mp (by rw [show y / 2^(q+135)=b from top];omega)
    obtain ⟨T,dead⟩ := finite_seeds_terminate_iff_mass_diverges.mpr md y
    apply dead
    apply ok y small _ T
    apply survivesTo_mono (show H≤208+(H+1) by omega)
    unfold SurvivesTo
    rw [trace_add,tr,eq]
    exact (OddDescent.glue _ (legal false 0).1 _ s (by simp [trace])).1
  intro tests
  apply finite_seeds_terminate_iff_mass_diverges.mp
  intro x
  apply Classical.byContradiction
  intro bad
  have live : Immortal x := fun H => Classical.byContradiction (fun e => bad ⟨H,e⟩)
  obtain ⟨s,b,lo,hi,even,tip,a⟩ := Endpoint.phase (nonzero live)
  let p := (x.log2+s-1799+9)%16
  have hp : p<16 := by unfold p;omega
  obtain ⟨m,H,l,test⟩ := tests b tip p hp (x.log2+s+20146)
  let q := target p m
  have lim := target_spec p m hp
  have size : x.log2+s+20146≤q ∧ q%16=(x.log2+s-1799+9)%16 :=
    ⟨Nat.le_trans l lim.1,lim.2.1⟩
  let t := q+135+1799-x.log2
  have band : iter F t x >>> (q+135)=b := by
    have g := a t (by unfold t;omega) (by unfold t;omega)
    rwa [show x.log2+t-1799=q+135 by unfold t;omega] at g
  obtain ⟨U,iz,j⟩ := JointThird.forced live (by unfold t;omega) (by unfold t;omega)
    (by unfold t;omega) band tip
  have six := of_joint j
  exact test U six (fifth (m:=m+1) (by omega) lim.2.2.2 tip six iz) (iz H)
#print axioms returns_head
#print axioms after_four
#print axioms fifth_iff
end SixMerge
