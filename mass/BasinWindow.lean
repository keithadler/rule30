import BasinSharp
import BasinAdvance
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint FiniteTransfer MixedClock
namespace CountLift.Basin
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- Align the origin block with the reset actually used by the lift. -/
theorem exactBlock {i h D Z : Nat} (wide : 99≤i) (head : h∈reps)
    (lo : 464≤D) (hi : D≤472) (all : Lift i h D Z) (z : Immortal Z) :
    ∃ Y, Many (i+(D-464)) (i+(D-464)+16) (i+(D-464)+459) Y 869922706427835735 := by
  let b := i+(D-464)
  obtain ⟨a,ha,p⟩ := shorten22 (r:=D-464) wide head all (by omega) (by omega)
  rw [show D-(D-464)=464 by omega] at p
  obtain ⟨u,t,e,_⟩ := p (List.replicate 459 true ++ List.replicate 5 true) (by rw [List.length_append,List.length_replicate,List.length_replicate])
  let Y := iter F 459 u
  have y : iter F 5 Y=Z := by unfold Y;rw [← iter_F_add];exact e
  have tr : trace Y 5=List.replicate 5 true := by
    rw [show 464=459+5 by decide,trace_add] at t
    exact List.append_inj_right t
      (by rw [trace_length,List.length_replicate])
  refine ⟨Y,?_⟩
  rw [← quota8]
  suffices aux : ∀ j, j≤8 → Many b (b+2*j) (b+459) Y (quota j) from aux 8 (by decide)
  intro j
  induction j with
  | zero => intro _;exact empty _ _ _
  | succ j ih =>
    intro small
    rw [quota]
    apply plus (u:=b+2*j) (by omega) (by omega) (ih (by omega))
    obtain ⟨c,hc,f⟩ := shorten22 (r:=D-464+2*j) wide head all (by omega) (by omega)
    rw [show D-(D-464+2*j)=464-2*j by omega] at f
    obtain ⟨xs,nd,len,ok⟩ := permanent (by omega) hc f z
    refine ⟨_,Nat.le_refl _,xs,nd,len,?_⟩
    intro x hx
    obtain ⟨sz,_,eq,imm⟩ := ok x hx
    dsimp [b]
    refine ⟨by omega,by omega,?_,imm⟩
    rw [show i+(D-464)+459-x.log2=464-2*j-5 by omega]
    apply (iter_F_and_trace_injective_on_seeds.2 5 _ _).mp
    refine ⟨?_,(backFive (by omega) (imm _) eq (startZero (by decide) (z 1))).trans tr.symm⟩
    rw [← iter_F_add,Nat.sub_add_cancel (by omega),eq,y]

theorem forced {y : Nat} (live : Immortal y) {k : Nat} (late : y.log2+24812≤k) :
    ∃ b Y, k≤b ∧ b≤k+23 ∧ Many b (b+16) (b+459) Y 869922706427835735 := by
  obtain ⟨i,l,u,_,f⟩ := progress live
  let n := (k-i+15)/16
  have hn : k≤i+16*n ∧ i+16*n≤k+15 := by unfold n;omega
  obtain ⟨d,Z,h,lo,hi,_,head,z,_,p⟩ := f n
  obtain ⟨Y,a⟩ := exactBlock (by omega) head (by omega) (by omega) p z
  exact ⟨_,Y,by omega,by omega,a⟩

#print axioms forced

def Deficient (b H : Nat) := ∀ Z m, Batch (fun x =>
    Family b (b+459) Z x ∧ SurvivesTo x (b+459-x.log2+H)) m → m<869922706427835735

theorem window_iff : MassDiverges ↔ ∀ M, ∃ k H, M≤k ∧
    ∀ b, k≤b → b≤k+23 → Deficient b H := by
  constructor
  · intro md M
    obtain ⟨H,ok⟩ := stabilize (2^(M+39))
    refine ⟨M,H,by omega,?_⟩
    rintro b _ hi Z m ⟨xs,_,len,a⟩
    apply Nat.lt_of_not_ge
    intro big
    obtain ⟨x,h⟩ := List.exists_mem_of_length_pos (show 0<xs.length by omega)
    obtain ⟨⟨_,sz,_,_⟩,s⟩ := a x h
    obtain ⟨T,dead⟩ := finite_seeds_terminate_iff_mass_diverges.mpr md x
    have small : x<2^(M+39) := Nat.lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_right (by decide) (by omega))
    exact dead (ok x small (survivesTo_mono (by omega) s) T)
  intro tests
  apply finite_seeds_terminate_iff_mass_diverges.mp
  intro y
  apply Classical.byContradiction
  intro bad
  have live : Immortal y := fun H => Classical.byContradiction (fun e => bad ⟨H,e⟩)
  obtain ⟨k,H,late,h⟩ := tests (y.log2+24812)
  obtain ⟨b,Y,l,u,m,big,xs,nd,len,p⟩ := forced live late
  apply Nat.not_lt_of_ge big
  apply h b l u Y
  refine ⟨xs,nd,len,?_⟩
  intro x hx
  obtain ⟨lo,hi,e,s⟩ := p x hx
  exact ⟨⟨lo,hi,e,s _⟩,s _⟩

#print axioms window_iff
end CountLift.Basin
