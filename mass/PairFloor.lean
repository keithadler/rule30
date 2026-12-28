import PairTest
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier ResetCount Adjacent Frame80
namespace Endpoint
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem pair_floor {q b H : Nat} (wide : 293≤q) (tip : b∈tips) (time : 11≤H)
    {w v : Word} (mw : w∈words 158) (mv : v∈words 158) (miss : MissingPair q b H w v) :
    q < H+135 := by
  apply Nat.lt_of_not_ge
  intro room
  have chk : tips.all (fun a => deepTips.any (fun c => decide (c >>> 135=a)))=true := by
    decide +kernel
  obtain ⟨c,hc,eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp chk b tip)
  obtain ⟨u,hu,lu,_⟩ := fill_even (n:=2*H) (by omega) (by omega)
  obtain ⟨bv,lv⟩ := sound mv
  let t := (v++u)++[false]
  let n := q-135
  let Y := Repeat84.join n (seedOfTrace t%2^n) c
  have deep : Y >>> n=c := Repeat84.drop _ _ _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  have band : Y >>> q=b := by
    rw [show q=n+135 by unfold n;omega,Nat.shiftRight_add,deep]
    exact of_decide_eq_true eq
  have same (i : Nat) (l : i≤n) : trace Y i=trace (seedOfTrace t) i := by
    apply (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mpr
    rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 l),Repeat84.crop,Nat.mod_mod,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 l)]
  have first : trace Y 158=v := by
    rw [same _ (by unfold n;omega),← trace_take _ 158 t.length
      (by unfold t; simp only [List.length_append];omega),(seedOfTrace_spec t).2]
    unfold t
    rw [List.append_assoc,List.take_append,lv,Nat.sub_self,List.take_zero,List.append_nil,
      List.take_of_length_le (by omega : v.length≤158)]
  have ok : SurvivesTo (seedOfTrace t) t.length := by
    unfold SurvivesTo
    rw [(seedOfTrace_spec t).2]
    exact (OddDescent.glue _ (Odd80.combine bv hu) [false] (by decide) (by decide)).1
  have live : SurvivesTo Y H := by
    unfold SurvivesTo
    rw [same _ (by unfold n;omega)]
    exact survivesTo_mono (by unfold t; simp only [List.length_append];omega) ok
  obtain ⟨h,hp,l⟩ := lift (by omega) tip band
  obtain ⟨x,r,e⟩ := realized (by omega) hp l (by omega) live w (sound mw).1 (sound mw).2
  exact miss Y ⟨band,deep.symm ▸ hc⟩ first h hp x r e
#print axioms pair_floor
end Endpoint
