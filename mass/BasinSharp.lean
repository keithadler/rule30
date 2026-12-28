import BasinCap
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint FiniteTransfer MixedClock
namespace CountLift.Basin
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
theorem shorten22 {i h D Z r : Nat} (wide : 99≤i) (head : h∈reps)
    (all : Lift i h D Z) (small : r≤22) (le : r≤D) :
    ∃ a∈HeadBand.s100, Lift (i+r) a (D-r) Z := by
  have cert : reps.all (fun b => (List.range 23).all
    (fun k => decide (iterR k b∈HeadBand.s100)))=true := by decide +kernel
  have mem := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp cert _ head)
    r (List.mem_range.mpr (by omega)))
  refine ⟨_,mem,?_⟩
  intro w len
  obtain ⟨x,tr,m,p⟩ := all (List.replicate r false++w)
    (by rw [List.length_append,List.length_replicate,len];omega)
  have eq : D=r+(D-r) := by omega
  rw [eq,trace_add] at tr
  rw [eq,iter_F_add] at m
  exact ⟨iter F r x,List.append_inj_right tr (by rw [trace_length,List.length_replicate]),m,
    by rw [show i+r-99=i-99+r by omega,iter_F_shiftRight,p]⟩


def AtReset (i j Y x : Nat) :=
  i≤x.log2 ∧ x.log2<i+2*j ∧ iter F (i+464-x.log2) x=Y ∧ SurvivesTo x (i+464-x.log2+11)

theorem attain {r h Y : Nat} (head : h∈reps)
    (lift : Lift (r+5077) h 472 Y) (live : SurvivesTo Y 11)
    (j : Nat) (small : j≤8) : Batch (AtReset (r+5085) j Y) (quota j) := by
  induction j with
  | zero => exact ⟨[],by simp,rfl,by simp⟩
  | succ j ih =>
    obtain ⟨xs,nd,len,p⟩ := ih (by omega)
    obtain ⟨b,hb,f⟩ := shorten22 (r:=8+2*j) (by omega) head lift (by omega) (by omega)
    rw [show 472-(8+2*j)=464-2*j by omega] at f
    have a : Batch (fun x => AtReset (r+5085) (j+1) Y x ∧ x.log2=r+5085+2*j)
        (tally (464-2*j)) := by
      apply collect (obs:=fun x => trace x (464-2*j)) (unique _)
      intro w m
      obtain ⟨legal,l⟩ := sound m
      obtain ⟨x,tr,e,hi⟩ := f w l
      have sz := (size_of_head (k:=r+5077+(8+2*j)) (u:=x) (by omega) (by rwa [hi])).2
      refine ⟨x,⟨⟨by omega,by omega,?_,?_⟩,by omega⟩,tr⟩
      · rwa [show r+5085+464-x.log2=464-2*j by omega]
      rw [show r+5085+464-x.log2=464-2*j by omega]
      unfold SurvivesTo
      rw [trace_add,tr,e]
      exact (OddDescent.glue w legal _ live (by intro he; have hh := trace_length Y 11; rw [he] at hh; contradiction)).1
    obtain ⟨ys,dd,ln,q⟩ := a
    refine ⟨xs++ys,List.nodup_append.mpr ⟨nd,dd,?_⟩,by rw [List.length_append,len,ln,quota],?_⟩
    · intro x hx y hy eq
      subst y
      exact Nat.ne_of_lt (p x hx).2.1 (q x hy).2
    intro x hx
    rcases List.mem_append.mp hx with m|m
    · obtain ⟨l,u,t⟩ := p x m
      exact ⟨l,by omega,t⟩
    exact (q x m).1


theorem sharp (r : Nat) :
    ∃ Z, Batch (Family (r+5085) (r+5085+459) Z) 869922706427835735 := by
  have tip : ChainBand.band[6]!∈tips := List.mem_cons.mpr (.inl rfl)
  obtain ⟨h,head,c,_,l⟩ := universal tip
  let w := [false,true,true,true,true,true,false,true,true,true,true]
  obtain ⟨Y,top,tr⟩ := planted (r:=r) (c:=c) (w++List.replicate (r+39) true)
    (by rw [List.length_append,List.length_replicate,show w.length=11 by rfl];omega)
  have live : SurvivesTo Y 11 := by
    unfold SurvivesTo
    rw [← trace_take _ 11 (r+50) (by omega),tr,← show w.length=11 by rfl,List.take_left]
    decide
  have z : Y.testBit 0=false := startZero (by decide) live
  have a := attain head (l r Y top) live 8 (by decide)
  rw [quota8] at a
  obtain ⟨xs,nd,len,p⟩ := a
  obtain ⟨u,m⟩ := List.exists_mem_of_length_pos (show 0<xs.length by omega)
  obtain ⟨_,v,e,s⟩ := p u m
  refine ⟨iter F (r+5085+464-u.log2-5) u,xs,nd,len,?_⟩
  intro x hx
  obtain ⟨lo,hi,eq,ok⟩ := p x hx
  refine ⟨lo,hi,?_,survivesTo_mono (by omega) ok⟩
  rw [show r+5085+459-x.log2=r+5085+464-x.log2-5 by omega]
  apply (iter_F_and_trace_injective_on_seeds.2 5 _ _).mp
  refine ⟨?_,(backFive (by omega) ok eq z).trans (backFive (by omega) s e z).symm⟩
  rw [← iter_F_add,← iter_F_add,Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega),eq,e]

#print axioms ceiling
#print axioms early
#print axioms sharp
end CountLift.Basin
