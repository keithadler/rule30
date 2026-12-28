import CountContradiction
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint Continuation
namespace CountLift
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 8192

theorem last50 {r c Z : Nat} (mem : c∈MarkerBand.band)
    (head : Z >>> (r+50)=iterR 50 c)
    (w : List Bool) (len : w.length=50) :
    ∃ y, trace y 50=w ∧ iter F 50 y=Z ∧ y >>> (r+640)=c >>> 640 := by
  let x := c <<< r
  have high : x >>> r=c := by simp [x]
  obtain ⟨p,_,law⟩ := List.any_eq_true.mp (List.all_eq_true.mp MarkerBand.routes _ mem)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at law
  have agree : History.Agree Z (iter F w.length x) (r+w.length) := by
    rw [len]
    have eq : Z >>> (r+50)=iter F 50 x >>> (r+50) := by
      rw [iter_F_shiftRight,high,head]
    intro i h
    have e := congrArg (fun u : Nat => u.testBit (i-(r+50))) eq
    simp only [Nat.testBit_shiftRight,Nat.add_sub_of_le h] at e
    exact e
  rw [← high] at law
  obtain ⟨y,t,e,a⟩ := History.flexible p x r 640 law.2 w (len.trans law.1.symm) Z agree
  rw [len] at t e
  refine ⟨y,t,e,?_⟩
  rw [← high,← Nat.shiftRight_add]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight]
  exact a _ (by omega)


theorem universal {b : Nat} (tip : b∈tips) :
    ∃ h∈reps, ∃ c∈MarkerBand.band, ∀ r Z, Z >>> (r+50)=iterR 50 c →
      Lift (r+5077) h (332+140) Z := by
  have test : FifthBand.band.all (fun m => MarkerBand.band.any
      (fun c => decide (c >>> 640=m)))=true := by decide +kernel
  obtain ⟨c,mem,e⟩ := List.any_eq_true.mp (List.all_eq_true.mp test _ (heads tip).2.2.2.1)
  obtain ⟨h,head,l⟩ := lift422 tip
  refine ⟨h,head,c,mem,?_⟩
  intro r Z top w len
  obtain ⟨Y,tr,m,p⟩ := last50 mem top (w.drop 422) (by rw [List.length_drop,len])
  rw [of_decide_eq_true e] at p
  obtain ⟨x,t,f,g⟩ := l (r+376) Y p (w.take 422) (by rw [List.length_take,len];omega)
  refine ⟨x,?_,?_,g⟩
  · rw [show 332+140=422+50 by decide,trace_add,t,f,tr,List.take_append_drop]
  rw [show 332+140=422+50 by decide,iter_F_add,f,m]

theorem planted {r c : Nat} (w : Word) (len : w.length=r+50) :
    ∃ Z, Z >>> (r+50)=iterR 50 c ∧ trace Z (r+50)=w := by
  let Z := Repeat84.join (r+50) (seedOfTrace w) (iterR 50 c)
  obtain ⟨lt,e⟩ := seedOfTrace_spec w
  rw [len] at lt e
  refine ⟨Z,Repeat84.drop _ _ _ lt,Eq.trans ?_ e⟩
  apply (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mpr
  unfold Z
  rw [Repeat84.crop]

theorem abundance_finite {b : Nat} (tip : b∈tips) (r : Nat) :
    ∃ h∈reps, ∃ c∈MarkerBand.band,
      Batch (fun Z => Z >>> (r+50)=iterR 50 c ∧ Z.testBit 0=false ∧
        Saturated (r+5077) h 140 Z (r+50)) (tally (2*((r+50)/2))) := by
  obtain ⟨h,head,c,mem,l⟩ := universal tip
  let n := 2*((r+50)/2)
  refine ⟨h,head,c,mem,?_⟩
  apply collect (obs:=fun Z => trace Z n) (unique n)
  intro v mv
  obtain ⟨legal,len⟩ := sound mv
  let w := (v++[false]).take (r+50)
  have lw : w.length=r+50 := by
    unfold w;rw [List.length_take,List.length_append];simp only [List.length_cons,List.length_nil]
    unfold n at *;omega
  obtain ⟨Z,top,tr⟩ := planted (c:=c) w lw
  have eq : trace Z n=v := by
    rw [← trace_take _ n (r+50) (by unfold n;omega),tr]
    unfold w
    rw [List.take_take,Nat.min_eq_left (by unfold n;omega : n≤r+50),← len,List.take_left]
  have ok : SurvivesTo Z (r+50) := by
    unfold SurvivesTo
    rw [tr]
    have p : SurvivesTo (seedOfTrace (v++[false])) (v++[false]).length := by
      unfold SurvivesTo
      rw [(seedOfTrace_spec _).2]
      exact (OddDescent.glue v legal [false] (by decide) (by decide)).1
    have k : r+50≤(v++[false]).length := by
      rw [List.length_append,len];simp only [List.length_cons,List.length_nil];unfold n;omega
    have s := survivesTo_mono k p
    unfold SurvivesTo at s
    rw [← trace_take _ _ _ k,(seedOfTrace_spec _).2] at s
    exact s
  exact ⟨Z,⟨top,startZero (by omega) ok,saturate (by omega) head (l r Z top) (by omega) ok⟩,eq⟩
#print axioms universal
#print axioms abundance_finite
end CountLift
