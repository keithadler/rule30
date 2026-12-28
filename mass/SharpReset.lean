import SharpFloor
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint FiniteTransfer MixedClock
namespace CountLift.Basin

def ExcludeReset (b H : Nat) := ∀ Y, SurvivesTo Y H →
  ∀ m, Batch (AtReset b 8 Y) m → m<869922706427835735

theorem reset_iff {b H : Nat} (time : 11≤H) :
    Deficient b (H+5) ↔ ExcludeReset b H := by
  constructor
  · rintro test Y live m ⟨xs,nd,len,p⟩
    by_cases empty : m=0
    · omega
    obtain ⟨u,h⟩ := List.exists_mem_of_length_pos (show 0<xs.length by omega)
    obtain ⟨_,v,e,s⟩ := p u h
    have z : Y.testBit 0=false := startZero (by omega) live
    apply test (iter F (b+464-u.log2-5) u)
    refine ⟨xs,nd,len,?_⟩
    intro x hx
    obtain ⟨lo,hi,eq,ok⟩ := p x hx
    have more := prolong ok eq (by omega) live
    refine ⟨⟨lo,hi,?_,survivesTo_mono (by omega) ok⟩,survivesTo_mono (by omega) more⟩
    rw [show b+459-x.log2=b+464-x.log2-5 by omega]
    apply (iter_F_and_trace_injective_on_seeds.2 5 _ _).mp
    refine ⟨?_,(backFive (by omega) ok eq z).trans (backFive (by omega) s e z).symm⟩
    rw [← iter_F_add,← iter_F_add,Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega),eq,e]
  rintro test Z m ⟨xs,nd,len,p⟩
  apply Nat.lt_of_not_ge
  intro big
  have fam : Batch (Family b (b+459) Z) m := ⟨xs,nd,len,fun x hx => (p x hx).1⟩
  rcases ceiling (by omega) (by omega) fam with low|⟨_,_,z⟩
  · omega
  have reach (x : Nat) (hx : x∈xs) : iter F (b+464-x.log2) x=iter F 5 Z := by
    obtain ⟨_,u,e,_⟩ := (p x hx).1
    rw [show b+464-x.log2=b+459-x.log2+5 by omega,iter_F_add,e]
  obtain ⟨u,h⟩ := List.exists_mem_of_length_pos (show 0<xs.length by omega)
  obtain ⟨⟨_,hi,_,_⟩,s⟩ := p u h
  have last : readBit u (b+464-u.log2)=false := by unfold readBit;rw [reach u h];exact z
  let D := b+464-u.log2
  have even : D%2=0 := by
    apply Classical.byContradiction;intro bad
    have one := odd_read (h:=D) (by omega) (survivesTo_mono (by unfold D;omega) s)
    exact Bool.noConfusion (one.symm.trans last)
  have shift := survivesTo_shift_at_even_zero u (D/2) H (survivesTo_mono (by unfold D;omega) s)
  rw [show 2*(D/2)=D by omega] at shift
  have live := (shift last).1
  unfold D at live
  rw [reach u h] at live
  apply Nat.not_lt_of_ge big
  apply test _ live
  refine ⟨xs,nd,len,?_⟩
  intro x hx
  obtain ⟨l,t,_,ok⟩ := (p x hx).1
  exact ⟨l,t,reach x hx,survivesTo_mono (by omega) ok⟩
#print axioms reset_iff

theorem reset_window_iff : MassDiverges ↔ ∀ M, ∃ k H, M≤k ∧ 11≤H ∧
    ∀ b, k≤b → b≤k+23 → ExcludeReset b H := by
  rw [window_iff]
  constructor
  · intro h M
    obtain ⟨k,H,l,p⟩ := h M
    refine ⟨k,H+11,l,by omega,?_⟩
    intro b low high
    apply (reset_iff (by omega)).mp
    rintro Z m ⟨xs,nd,len,a⟩
    exact p b low high Z m ⟨xs,nd,len,fun x hx =>
      ⟨(a x hx).1,survivesTo_mono (by omega) (a x hx).2⟩⟩
  intro h M
  obtain ⟨k,H,l,t,p⟩ := h M
  exact ⟨k,H+5,l,fun b low high => (reset_iff t).mpr (p b low high)⟩
#print axioms reset_window_iff
end CountLift.Basin
