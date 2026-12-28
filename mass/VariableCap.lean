import BasinGrowth
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint FiniteTransfer
namespace CountLift
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

/-- The trace length itself records the starting index. -/
theorem variable_cap {P : Nat → Prop} {m Z D : Nat} (rows : Batch P m)
    (f : Nat → Nat) (endZero : Z.testBit 0=false)
    (law : ∀ x, P x → f x≤2*D ∧ SurvivesTo x (f x+11) ∧ iter F (f x) x=Z) :
    m≤capacity D := by
  obtain ⟨xs,nd,rfl,all⟩ := rows
  let obs := fun x => trace x (f x)
  have inj (x y : Nat) (a : P x) (b : P y) (eq : obs x=obs y) : x=y := by
    have len := congrArg List.length eq
    unfold obs at len eq
    rw [trace_length,trace_length] at len
    rw [len] at eq
    have hx := (law x a).2.2
    rw [len] at hx
    exact (iter_F_and_trace_injective_on_seeds.2 _ x y).mp ⟨hx.trans (law y b).2.2.symm,eq⟩
  have un : (xs.map obs).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun {x y} a b ne eq =>
      ne (inj x y (all x a) (all y b) eq)) nd
  rw [← List.length_map (f:=obs)]
  apply un.length_le_of_subset
  intro w mem
  obtain ⟨x,h,rfl⟩ := List.mem_map.mp mem
  obtain ⟨bound,s,e⟩ := law x (all x h)
  have last : readBit x (f x)=false := by unfold readBit;rw [e,endZero]
  apply contains _ (by unfold obs;rw [trace_length];exact bound)
  exact toBlocks (t:=0) (n:=f x) (by simpa using s) (startZero (by omega) s) (by simpa using last)

theorem next_zero {x t H : Nat} (s : SurvivesTo x (t+H)) (time : 20≤H) :
    ∃ j≤9, (iter F j (iter F t x)).testBit 0=false := by
  obtain ⟨d,h,z,_⟩ := survivesTo_exists_reset_in_five_even_steps x ((t+1)/2) 1
    (by decide) (survivesTo_mono (by omega) s)
  let j := 2*((t+1)/2+d)-t
  refine ⟨j,by unfold j;omega,?_⟩
  rw [← iter_F_add,show t+j=2*((t+1)/2+d) by unfold j;omega,z]

theorem recent {k n H Z m r : Nat} (time : 20≤H)
    (batch : Batch (fun x => Arrives k n H Z x ∧ k+16*n≤x.log2+16*r) m) :
    m≤capacity (240+8*r) := by
  obtain ⟨xs,nd,len,all⟩ := batch
  by_cases empty : m=0
  · omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (show 0<xs.length by omega)
  obtain ⟨_,_,eq,s⟩ := (all x hx).1
  obtain ⟨j,hj,z⟩ := next_zero s time
  rw [eq] at z
  apply variable_cap (P:=fun x => Arrives k n H Z x ∧ k+16*n≤x.log2+16*r)
    ⟨xs,nd,len,all⟩ (fun y => k+16*n+471-y.log2+j) z
  rintro y ⟨⟨_,_,e,l⟩,b⟩
  exact ⟨by omega,survivesTo_mono (by omega) l,by rw [iter_F_add,e]⟩
end CountLift
