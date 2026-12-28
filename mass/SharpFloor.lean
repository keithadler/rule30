import BasinWindow
import Earlier
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint FiniteTransfer MixedClock
namespace CountLift.Basin

theorem prolong {x D Y H : Nat} (s : SurvivesTo x (D+11)) (eq : iter F D x=Y)
    (time : 1≤H) (live : SurvivesTo Y H) : SurvivesTo x (D+H) := by
  have z : readBit x D=false := by unfold readBit;rw [eq];exact startZero time live
  have a := toBlocks (t:=0) (n:=D) (by simpa using s) (startZero (by omega) s) (by simpa using z)
  unfold SurvivesTo
  rw [trace_add,eq]
  exact (OddDescent.glue _ a _ live (by intro e;have := trace_length Y H;rw [e] at this;simp at this;omega)).1

theorem sustained (r : Nat) :
    ∃ Z, Batch (fun x => Family (r+5085) (r+5085+459) Z x ∧
      SurvivesTo x (r+5085+459-x.log2+(r+55))) 869922706427835735 := by
  have tip : ChainBand.band[6]!∈tips := List.mem_cons.mpr (.inl rfl)
  obtain ⟨h,head,c,_,l⟩ := universal tip
  obtain ⟨v,_,_,sv⟩ := free_seed (r+50)
  obtain ⟨Y,top,tr⟩ := planted (r:=r) (c:=c) _ (trace_length v (r+50))
  have live : SurvivesTo Y (r+50) := by unfold SurvivesTo;rw [tr];exact sv
  have z : Y.testBit 0=false := startZero (by omega) live
  have a := attain head (l r Y top) (survivesTo_mono (by omega) live) 8 (by decide)
  rw [quota8] at a
  obtain ⟨xs,nd,len,p⟩ := a
  obtain ⟨u,m⟩ := List.exists_mem_of_length_pos (show 0<xs.length by omega)
  obtain ⟨_,vhi,e,s⟩ := p u m
  refine ⟨iter F (r+5085+464-u.log2-5) u,xs,nd,len,?_⟩
  intro x hx
  obtain ⟨lo,hi,eq,ok⟩ := p x hx
  have more := prolong ok eq (by omega) live
  refine ⟨⟨lo,hi,?_,survivesTo_mono (by omega) ok⟩,survivesTo_mono (by omega) more⟩
  rw [show r+5085+459-x.log2=r+5085+464-x.log2-5 by omega]
  apply (iter_F_and_trace_injective_on_seeds.2 5 _ _).mp
  refine ⟨?_,(backFive (by omega) ok eq z).trans (backFive (by omega) s e z).symm⟩
  rw [← iter_F_add,← iter_F_add,Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega),eq,e]

theorem deficit_floor {b H : Nat} (big : 5085≤b) (h : Deficient b H) : b<H+5030 := by
  apply Nat.lt_of_not_ge
  intro bad
  obtain ⟨Z,xs,nd,len,p⟩ := sustained (b-5085)
  rw [Nat.sub_add_cancel big] at p
  apply Nat.lt_irrefl 869922706427835735
  exact h Z _ ⟨xs,nd,len,fun x hx => ⟨(p x hx).1,survivesTo_mono (by omega) (p x hx).2⟩⟩

#print axioms sustained
#print axioms deficit_floor
end CountLift.Basin
