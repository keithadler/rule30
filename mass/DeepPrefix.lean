import MixedOrbit
import ThirdGap
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint Repeat84 Continuation
open MixedClock
namespace CountLift.Header.Deep
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

open Run FiniteTransfer

def nine := block6 ++ (List.replicate 9 block10).flatten
def code : Nat := 0x2ace60c95042fe8b1295b64116

theorem legal : Blocks nine := by
  unfold nine
  have all (n : Nat) : Blocks (List.replicate n block10).flatten := by
    induction n with
    | zero => exact .empty
    | succ n ih => rw [List.replicate_succ,List.flatten_cons];exact .ten ih
  exact .six (all 9)

theorem code_iff (Y : Nat) : Y%2^102=code ↔ trace Y 102=nine++block6 := by
  have check : trace code 102=nine++block6 := by decide +kernel
  rw [←check,(trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1,
    Nat.mod_eq_of_lt (by decide : code<2^102)]

theorem observations {Y : Nat} (bits : Y%2^102=code) :
    Y%2^22=0x364116 ∧ readBit Y 96=false ∧
    ∀ i, i<9 → Complete Y (6+10*i) := by
  have tr := (code_iff Y).mp bits
  have bit (i : Nat) (h : i<102) : readBit Y i=readBit code i := by
    have e : trace Y 102=trace code 102 := tr.trans (by decide +kernel : trace code 102=nine++block6).symm
    have a := congrArg (fun w => w[i]?) e
    simp only [List.getElem?_eq_getElem (by rw [trace_length];omega : i<(trace Y 102).length),
      List.getElem?_eq_getElem (by rw [trace_length];omega : i<(trace code 102).length),
      trace_getElem _ _ _ h] at a
    exact Option.some.inj a
  refine ⟨?_,(bit 96 (by decide)).trans (by decide +kernel),?_⟩
  · rw [← Nat.mod_mod_of_dvd Y (show 2^22 ∣ 2^102 from Nat.pow_dvd_pow 2 (by decide)),bits]
    decide +kernel
  intro i hi
  have check : (List.range 9).all (fun n => decide (readBit code (6+10*n)=false ∧
      readBit code (6+10*n+6)=true ∧ readBit code (6+10*n+10)=false))=true := by decide +kernel
  obtain ⟨a,b,c⟩ := of_decide_eq_true (List.all_eq_true.mp check i (List.mem_range.mpr hi))
  unfold Complete gap
  rw [bit _ (by omega),bit (6+10*i+6) (by omega),bit (6+10*i+10) (by omega),a,b,c]
  simp

theorem prescribed {y : Nat} (live : Immortal y) :
    ∃ b∈tips, ∃ c p, Fits b c ∧ p<16 ∧ ∀ r, y.log2+27765≤r → r%16=p →
      ∃ Y : Nat, Y >>> (r+50)=iterR 50 c ∧ Y%2^102=code ∧ Immortal Y := by
  obtain ⟨b,tip,c,p,fit,hp,f⟩ := progression live
  refine ⟨b,tip,c,p,fit,hp,?_⟩
  intro r l h
  obtain ⟨d,Z,lo,hi,e,g⟩ := f r l h
  obtain ⟨v,a,len,t⟩ := fill_even (n:=d-96) (by omega) (by omega)
  have n : nine.length=96 := by decide
  obtain ⟨Y,top,s,tr,_⟩ := g _ (concat legal a) (by rw [List.length_append,n,len];omega)
  refine ⟨Y,top,(code_iff Y).mpr ?_,s⟩
  rw [← trace_take _ 102 d (by omega),tr,List.take_append,
    List.take_of_length_le (by omega : nine.length≤102),n,show 102-96=6 by decide,t]

#print axioms prescribed
#print axioms observations
end CountLift.Header.Deep
