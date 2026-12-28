import FreeEndpoint
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier Endpoint Frame80 Adjacent
namespace FreeEndpoint
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

def Fiber (r c Z d : Nat) (w : List Bool) (x : Nat) :=
  trace x d=w ∧ iter F d x=Z ∧ x >>> (r+2525+(232-d))=iterR (232-d) (c >>> 2525)

/-- For every depth up to 232, all prescribed observations are possible,
including when the lower endpoint bits are changed independently. -/
theorem complete {r c Z d : Nat} (mem : c∈ThirdBand.band)
    (head : Z >>> (r+232)=iterR 232 c) (le : d≤232)
    (w : List Bool) (len : w.length=d) :
    ∃ x, Fiber r c Z d w x ∧ ∀ y, iter F d y=Z → trace y d=w → y=x := by
  let m := 232-d
  have h : m+d=232 := by unfold m;omega
  obtain ⟨x,t,f,a⟩ := any_word mem head (List.replicate m false++w)
    (by rw [List.length_append,List.length_replicate,len,h])
  rw [← h,trace_add] at t
  rw [← h,iter_F_add] at f
  have tr := List.append_inj_right t (by rw [trace_length,List.length_replicate])
  refine ⟨iter F m x,⟨tr,f,?_⟩,?_⟩
  · rw [iter_F_shiftRight,a]
  intro y e k
  exact (iter_F_and_trace_injective_on_seeds.2 d _ _).mp ⟨e.trans f.symm,k.trans tr.symm⟩

theorem no_deficit {r c Z d H : Nat} (mem : c∈ThirdBand.band)
    (head : Z >>> (r+232)=iterR 232 c) (le : d≤232)
    (w : List Bool) (len : w.length=d) (legal : Blocks w)
    (alive : SurvivesTo Z (H+1)) :
    ∃ x, Fiber r c Z d w x ∧ SurvivesTo x (d+(H+1)) := by
  obtain ⟨x,h,_⟩ := complete mem head le w len
  refine ⟨x,h,?_⟩
  unfold SurvivesTo
  rw [trace_add,h.1,h.2.1]
  exact (OddDescent.glue _ legal _ alive (by simp [trace])).1

theorem permanent {r c Z d : Nat} (mem : c∈ThirdBand.band)
    (head : Z >>> (r+232)=iterR 232 c) (le : d≤232)
    (w : List Bool) (len : w.length=d) (legal : Blocks w)
    (live : Immortal Z) :
    ∃ x, Fiber r c Z d w x ∧ Immortal x := by
  obtain ⟨x,h,only⟩ := complete mem head le w len
  refine ⟨x,h,fun H => ?_⟩
  obtain ⟨y,g,s⟩ := no_deficit mem head le w len legal (live (H+1))
  rw [only y g.2.1 g.1] at s
  exact survivesTo_mono (by omega) s
#print axioms complete
#print axioms no_deficit
#print axioms permanent
end FreeEndpoint
