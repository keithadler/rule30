import OuterProgress
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint FiniteTransfer Continuation
namespace CountLift.Header
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 8192
theorem concat {w u : Word} (a : Blocks w) (b : Blocks u) : Blocks (w++u) := by
  induction a with
  | empty => exact b
  | six _ ih => rw [List.append_assoc];exact .six ih
  | ten _ ih => rw [List.append_assoc];exact .ten ih

def Test (r c H : Nat) (w : Word) := ∀ Y : Nat,
  Y >>> (r+50)=iterR 50 c → trace Y 22=w++block6 → ¬ SurvivesTo Y H

theorem mass_iff : MassDiverges ↔ ∀ b∈tips, ∀ c, Fits b c → ∀ p, p<16 → ∀ M,
    ∃ r H w, M≤r ∧ r%16=p ∧ Blocks w ∧ w.length=16 ∧ Test r c H w := by
  constructor
  · intro md b tip c fit p hp M
    let r := 16*M+p
    obtain ⟨H,ok⟩ := stabilize ((iterR 50 c+1)*2^(r+50))
    refine ⟨r,H,block6++(block10++[]),by unfold r;omega,by unfold r;omega,.six (.ten .empty),rfl,?_⟩
    intro Y top _ s
    obtain ⟨T,dead⟩ := finite_seeds_terminate_iff_mass_diverges.mpr md Y
    apply dead
    refine ok Y ?_ s T
    rw [Nat.shiftRight_eq_div_pow] at top
    exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mp (by omega)
  intro tests
  apply finite_seeds_terminate_iff_mass_diverges.mp
  intro y
  apply Classical.byContradiction
  intro bad
  have live : Immortal y := fun H => Classical.byContradiction (fun e => bad ⟨H,e⟩)
  obtain ⟨b,tip,c,p,fit,hp,all⟩ := progression live
  obtain ⟨r,H,w,late,res,legal,len,test⟩ := tests b tip c fit p hp (y.log2+22265)
  obtain ⟨d,Z,lo,hi,even,f⟩ := all r late res
  obtain ⟨v,a,l,t⟩ := fill_even (n:=d-16) (by omega) (by omega)
  obtain ⟨Y,top,imm,tr,_⟩ := f _ (concat legal a) (by rw [List.length_append,len,l];omega)
  refine test Y top ?_ (imm H)
  rw [← trace_take _ 22 d (by omega),tr,List.take_append,
    List.take_of_length_le (by omega : w.length≤22),len,show 22-16=6 by decide,t]

#print axioms progression
#print axioms mass_iff
end CountLift.Header
