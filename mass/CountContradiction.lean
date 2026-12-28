import CountGroups
import CountArithmetic
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint FiniteTransfer
namespace CountLift
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem amplified {y : Nat} (live : Immortal y) :
    ∃ i, y.log2+24798≤i ∧ i≤y.log2+24812 ∧ ∀ n,
      ∃ d Z h, 132≤d ∧ d≤140 ∧ d%2=0 ∧ h∈reps ∧ Immortal Z ∧
        Z=iter F (i+16*n+332+d-y.log2) y ∧
        31236≤tally d ∧ 186433323487207884≤tally (332+d) ∧
        Batch (Group (i+16*n) h 332 d Z) (tally d) ∧
        Batch (Permanent (i+16*n) h (332+d) Z) (tally (332+d)) := by
  obtain ⟨i,lo,hi,_,all⟩ := progress live
  refine ⟨i,lo,hi,?_⟩
  intro n
  obtain ⟨d,Z,h,l,u,e,head,z,eq,p⟩ := all n
  have count := bounds l u e
  exact ⟨d,Z,h,l,u,e,head,z,eq,count.1,count.2.1,groups (by omega) head p z,
    all_live (by omega) head p z⟩

/-- Simultaneous saturation of the total and all reset groups at tick 332. -/
def Saturated (i h d Z H : Nat) :=
  Full i h (332+d) Z H ∧ Batch (FiniteGroup i h 332 d Z H) (tally d)

theorem saturate {i h d Z H : Nat} (wide : 99≤i) (head : h∈reps)
    (l : Lift i h (332+d) Z) (pos : 1≤H) (live : SurvivesTo Z H) :
    Saturated i h d Z H :=
  ⟨full wide head l pos live,finite_groups wide head l pos live⟩

theorem upper {i h d Z H m n : Nat} (time : 11≤H) (zero : Z.testBit 0=false)
    (b : Batch (Row i h (332+d) Z H) m) (g : Batch (FiniteGroup i h 332 d Z H) n) :
    m≤tally (332+d) ∧ n≤tally d :=
  ⟨bound time zero b,cap g (fun _ a => ⟨survivesTo_mono (by omega) a.2.1,a.1⟩) zero⟩

def Deficit (i H : Nat) := ∀ d, 132≤d → d≤140 → d%2=0 → ∀ h∈reps,
    ∀ Z : Nat, Z.testBit 0=false → ¬Saturated i h d Z H

theorem mass_iff : MassDiverges ↔ ∀ p, p<16 → ∀ M,
    ∃ i H, M≤i ∧ i%16=p ∧ 11≤H ∧ Deficit i H := by
  constructor
  · intro md p hp M
    let i := 16*M+p
    obtain ⟨T,ok⟩ := stabilize (2^(i+1))
    refine ⟨i,T+11,by unfold i;omega,by unfold i;omega,by omega,?_⟩
    rintro d l h e a _ Z _ ⟨⟨xs,_,len,all⟩,_⟩
    have pos := (bounds l h e).2.1
    obtain ⟨x,m⟩ := List.exists_mem_of_length_pos (by omega : 0<xs.length)
    obtain ⟨sz,_,_,s⟩ := all x m
    obtain ⟨H,dead⟩ := finite_seeds_terminate_iff_mass_diverges.mpr md x
    exact dead (ok x (by rw [← sz];exact Nat.lt_log2_self) (survivesTo_mono (by omega) s) H)
  intro test
  apply finite_seeds_terminate_iff_mass_diverges.mp
  intro y
  apply Classical.byContradiction
  intro bad
  have live : Immortal y := fun H => Classical.byContradiction (fun e => bad ⟨H,e⟩)
  obtain ⟨i,lo,_,_,all⟩ := progress live
  obtain ⟨j,H,l,res,time,no⟩ := test (i%16) (by omega) i
  obtain ⟨d,Z,h,a,b,e,mem,z,_,lift⟩ := all ((j-i)/16)
  rw [show i+16*((j-i)/16)=j by omega] at lift
  exact no d a b e h mem Z (startZero (by decide : 0<1) (z 1))
    (saturate (by omega) mem lift (by omega) (z H))
#print axioms amplified
#print axioms upper
#print axioms mass_iff
end CountLift
