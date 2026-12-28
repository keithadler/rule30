import JointSix
import EndpointFreedom
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint
namespace JointThird
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 8192

theorem source {b : Nat} (tip : b∈tips) :
    ∃ c∈ThirdBand.band, iterR 24 (c >>> 2525) ∈ deepTips ∧
      iterR 24 (c >>> 2525) >>> 135=b := by
  have law : tips.all (fun a => ThirdBand.band.any (fun c =>
      decide (iterR 24 (c >>> 2525) ∈ deepTips ∧
        iterR 24 (c >>> 2525) >>> 135=a)))=true := by decide +kernel
  obtain ⟨c,m,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp law b tip)
  exact ⟨c,m,of_decide_eq_true h⟩

/-- There is no restriction on the endpoint below the chosen band. -/
theorem unrestricted {b : Nat} (tip : b∈tips) :
    ∃ c∈ThirdBand.band, ∀ r U, U >>> (r+232)=iterR 232 c →
      Full (r+2549) b U := by
  obtain ⟨c,mem,deep,head⟩ := source tip
  refine ⟨c,mem,?_⟩
  intro r U h w _ l
  obtain ⟨x,⟨tr,m,eq⟩,_⟩ := FreeEndpoint.complete mem h (by decide : 208≤232) w l
  rw [show r+2525+(232-208)=r+2549 by omega] at eq
  refine ⟨x,⟨?_,?_⟩,tr,m⟩
  · rw [Nat.shiftRight_add,eq]; exact head
  rw [Nat.add_sub_cancel,eq]; exact deep

/-- Every legal observation prefix that fits below this band can accompany
the six synchronized branches, at every width in range. -/
theorem arbitrary_tail {q b : Nat} (wide : 2549≤q) (tip : b∈tips) (v : Word)
    (n : v.length≤q-2317) (legal : accept v=true) :
    ∃ U, Joint q b U ∧ trace U v.length=v ∧ SurvivesTo U v.length := by
  obtain ⟨c,_,all⟩ := unrestricted tip
  let r := q-2549
  let U := Repeat84.join (r+232) (seedOfTrace v%2^(r+232)) (iterR 232 c)
  have h : U >>> (r+232)=iterR 232 c := Repeat84.drop _ _ _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  have f := all r U h
  rw [show r+2549=q by unfold r;omega] at f
  have t : trace U v.length=v := by
    apply Eq.trans _ (seedOfTrace_spec v).2
    apply (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mpr
    have dvd := Nat.pow_dvd_pow 2 (show v.length≤r+232 by unfold r;omega)
    unfold U
    rw [← Nat.mod_mod_of_dvd _ dvd,Repeat84.crop,Nat.mod_mod,Nat.mod_mod_of_dvd _ dvd]
  exact ⟨U,joint f,t,by unfold SurvivesTo;rw [t];exact legal⟩

theorem floor {q b H : Nat} (wide : 2549≤q) (tip : b∈tips)
    (miss : ∀ U, SurvivesTo U H → ¬Joint q b U) : q-2317<H := by
  apply Nat.lt_of_not_ge
  intro l
  obtain ⟨w,hw,len,_⟩ := fill_even (n:=2*(H+11)) (by omega) (by omega)
  let t := w++[false]
  have long : H≤t.length := by unfold t;rw [List.length_append];omega
  have s : SurvivesTo (seedOfTrace t) t.length := by
    unfold SurvivesTo
    rw [(seedOfTrace_spec t).2]
    exact (OddDescent.glue _ hw [false] (by decide) (by decide)).1
  obtain ⟨U,j,_,ok⟩ := arbitrary_tail wide tip (trace (seedOfTrace t) H)
    (by rw [trace_length];omega) (survivesTo_mono long s)
  rw [trace_length] at ok
  exact miss U ok j
#print axioms unrestricted
#print axioms arbitrary_tail
#print axioms floor
end JointThird
