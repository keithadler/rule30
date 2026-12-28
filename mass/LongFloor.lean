import SingleReset
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint Continuation
namespace CountLift.Basin
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 8192

theorem last96 {r c Z : Nat} (mem : c∈LongBand.band)
    (head : Z >>> (r+96)=iterR 96 c)
    (w : List Bool) (len : w.length=96) :
    ∃ y, trace y 96=w ∧ iter F 96 y=Z ∧ y >>> (r+1140)=c >>> 1140 := by
  let x := c <<< r
  have high : x >>> r=c := by simp [x]
  obtain ⟨p,_,law⟩ := List.any_eq_true.mp (List.all_eq_true.mp LongBand.routes _ mem)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at law
  have agree : History.Agree Z (iter F w.length x) (r+w.length) := by
    rw [len]
    have eq : Z >>> (r+96)=iter F 96 x >>> (r+96) := by
      rw [iter_F_shiftRight,high,head]
    intro i h
    have e := congrArg (fun u : Nat => u.testBit (i-(r+96))) eq
    simp only [Nat.testBit_shiftRight,Nat.add_sub_of_le h] at e
    exact e
  rw [← high] at law
  obtain ⟨y,t,e,a⟩ := History.flexible p x r 1140 law.2 w (len.trans law.1.symm) Z agree
  rw [len] at t e
  refine ⟨y,t,e,?_⟩
  rw [← high,← Nat.shiftRight_add]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight]
  exact a _ (by omega)


theorem universal518 {b : Nat} (tip : b∈tips) :
    ∃ h∈reps, ∃ c∈LongBand.band, ∀ r Z, Z >>> (r+96)=iterR 96 c →
      Lift (r+5577) h (422+96) Z := by
  have test : FifthBand.band.all (fun m => LongBand.band.any
      (fun c => decide (c >>> 1140=m)))=true := by decide +kernel
  obtain ⟨c,mem,e⟩ := List.any_eq_true.mp (List.all_eq_true.mp test _ (heads tip).2.2.2.1)
  obtain ⟨h,head,l⟩ := lift422 tip
  refine ⟨h,head,c,mem,?_⟩
  intro r Z top w len
  obtain ⟨Y,tr,m,p⟩ := last96 mem top (w.drop 422) (by rw [List.length_drop,len])
  rw [of_decide_eq_true e] at p
  obtain ⟨x,t,f,g⟩ := l (r+876) Y p (w.take 422) (by rw [List.length_take,len];omega)
  refine ⟨x,?_,?_,g⟩
  · rw [trace_add,t,f,tr,List.take_append_drop]
  rw [iter_F_add,f,m]

theorem planted96 {r c : Nat} (w : Word) (len : w.length=r+96) :
    ∃ Z, Z >>> (r+96)=iterR 96 c ∧ trace Z (r+96)=w := by
  let Z := Repeat84.join (r+96) (seedOfTrace w) (iterR 96 c)
  obtain ⟨lt,e⟩ := seedOfTrace_spec w
  rw [len] at lt e
  refine ⟨Z,Repeat84.drop _ _ _ lt,Eq.trans ?_ e⟩
  apply (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mpr
  unfold Z
  rw [Repeat84.crop]

theorem planted_groups {b D : Nat} (wide : 5599≤b) (lo : 32≤D) (hi : D≤40) :
    ∃ Z : Nat, Z.testBit 0=false ∧ Batch (fun Y => FullReset b Y ∧ SurvivesTo Y (b+2*D-5535) ∧ iter F D Y=Z) (tally D) := by
  let r := b+D-5631
  have tip : ChainBand.band[6]!∈tips := List.mem_cons.mpr (.inl rfl)
  obtain ⟨h,head,c,_,l⟩ := universal518 tip
  obtain ⟨v,_,_,sv⟩ := free_seed (r+96)
  obtain ⟨Z,top,tr⟩ := planted96 (r:=r) (c:=c) _ (trace_length v (r+96))
  have live : SurvivesTo Z (r+96) := by unfold SurvivesTo;rw [tr];exact sv
  have lift := l r Z top
  have eq : r+5631=b+D := by unfold r;omega
  rw [show 422+96=b-(r+5577)+464+D by omega] at lift
  refine ⟨Z,startZero (by omega) live,?_⟩
  apply collect (obs:=fun Y => trace Y D) (unique D)
  intro w m
  obtain ⟨g,len⟩ := sound m
  obtain ⟨Y,t,e,q⟩ := CountLift.split lift w len
  have s : SurvivesTo Y (D+(r+96)) := by
    unfold SurvivesTo
    rw [trace_add,t,e]
    exact (OddDescent.glue w g _ live (by intro z;have := trace_length Z (r+96);rw [z] at this;simp at this)).1
  have full := saturateAt (b:=b) (by omega) (by omega) (by omega) head q
    (survivesTo_mono (by omega) s) 8 (by decide)
  rw [quota8] at full
  exact ⟨Y,⟨full,survivesTo_mono (by omega) s,e⟩,t⟩

theorem rare_floor {b H : Nat} (wide : 5599≤b) (test : Rare b H) : b<H+5455 := by
  apply Nat.lt_of_not_ge
  intro bad
  obtain ⟨Z,_,xs,nd,len,p⟩ := planted_groups (D:=40) wide (by decide) (by decide)
  have c : tally 40=7 := (counts 40 (by decide)).trans (by decide +kernel)
  rw [c] at len
  have a := test 40 (by decide) (by decide) Z 7
    ⟨xs,nd,len,fun Y h => ⟨(p Y h).1,survivesTo_mono (by omega) (p Y h).2.1,(p Y h).2.2⟩⟩
  omega
#print axioms planted_groups
#print axioms rare_floor
end CountLift.Basin
