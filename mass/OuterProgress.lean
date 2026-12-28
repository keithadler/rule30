import OuterBand
import BasinWindow
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint FiniteTransfer Continuation
namespace CountLift.Header
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 8192
theorem rewind {y t d q : Nat} (nz : y≠0) (late : 27500+40≤t+d)
    (width : q+5499=y.log2+t) (hi : d≤40)
    (w : Word) (len : w.length=d) :
    ∃ Y, trace Y d=w ∧ iter F d Y=iter F (t+d) y ∧
      Y >>> q=iter F t y >>> q := by
  let m := 40-d
  let a := t-m
  let r := y.log2+a-5999
  have pos : 27500≤a ∧ a+m=t ∧ m+d=40 := by unfold a m; omega
  have mem := OuterBand.ready.2 y nz a r pos.1 (by unfold r; omega)
  obtain ⟨p,_,law⟩ := List.any_eq_true.mp (List.all_eq_true.mp OuterBand.routes _ mem)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at law
  obtain ⟨x,tr,eq,ag⟩ := History.rewind p _ _ _ law.2 (List.replicate m false++w)
    (by rw [List.length_append,List.length_replicate,len,law.1];omega)
  rw [List.length_append,List.length_replicate,len,trace_add] at tr
  rw [List.length_append,List.length_replicate,len,← iter_F_add,
    show a+(m+d)=t+d by omega,iter_F_add] at eq
  have high : x >>> (r+500)=iter F a y >>> (r+500) := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight]
    exact ag _ (by omega)
  refine ⟨iter F m x,List.append_inj_right tr (by rw [trace_length,List.length_replicate]),eq,?_⟩
  rw [show q=r+500+m by unfold r; omega,← pos.2.1,iter_F_add,iter_F_shiftRight,
      iter_F_shiftRight,high]

def Fits (b c : Nat) := c∈MarkerBand.band ∧ c >>> 640=marker b

theorem fixed {b : Nat} (tip : b∈tips) :
    ∃ c, Fits b c ∧ ∀ a, Fits b a → a=c := by
  have test : FifthBand.band.all (fun m => MarkerBand.band.any
      (fun c => decide (c >>> 640=m)))=true := by decide +kernel
  obtain ⟨c,mem,e⟩ := List.any_eq_true.mp (List.all_eq_true.mp test _ (heads tip).2.2.2.1)
  have uniq : MarkerBand.band.all (fun a => MarkerBand.band.all (fun d =>
    decide (a >>> 640 ≠ d >>> 640 ∨ a=d)))=true := by decide +kernel
  refine ⟨c,⟨mem,of_decide_eq_true e⟩,?_⟩
  rintro a ⟨ma,eq⟩
  exact (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp uniq _ ma) _ mem)).resolve_left
    (fun no => no (eq.trans (of_decide_eq_true e).symm))

theorem full {b c r Y : Nat} (tip : b∈tips) (fit : Fits b c)
    (top : Y >>> (r+50)=iterR 50 c) :
    ∃ h∈reps, Lift (r+5077) h 472 Y := by
  obtain ⟨h,head,l⟩ := lift422 tip
  refine ⟨h,head,?_⟩
  intro w len
  obtain ⟨Z,tr,m,p⟩ := last50 fit.1 top (w.drop 422) (by rw [List.length_drop,len])
  rw [fit.2] at p
  obtain ⟨x,t,f,g⟩ := l (r+376) Z p (w.take 422) (by rw [List.length_take,len];omega)
  refine ⟨x,?_,?_,g⟩
  · rw [show 472=422+50 by decide,trace_add,t,f,tr,List.take_append_drop]
  rw [show 472=422+50 by decide,iter_F_add,f,m]

theorem topAt {y b c t r : Nat} (nz : y≠0) (tip : b∈tips) (fit : Fits b c)
    (late : 27500≤t) (size : y.log2+t=r+5235)
    (phaseAt : iter F t y >>> (y.log2+t-1799)=b) :
    iter F (t+314) y >>> (r+50)=iterR 50 c := by
  have high := FifthBand.ready.2 y nz t (r+376) (by omega) (by omega)
  have eq := (heads tip).2.2.2.2 _ high (by
    rw [← Nat.shiftRight_add,show r+376+3060=y.log2+t-1799 by omega,phaseAt])
  have mem := MarkerBand.ready.2 y nz (t+264) r (by omega) (by omega)
  have id : Fits b (iter F (t+264) y >>> r) := by
    refine ⟨mem,?_⟩
    rw [← Nat.shiftRight_add,iter_F_add,show r+640=r+376+264 by omega,iter_F_shiftRight,eq]
    rfl
  obtain ⟨_,_,uniq⟩ := fixed tip
  rw [show t+314=t+264+50 by omega,iter_F_add,iter_F_shiftRight,(uniq _ id).trans (uniq _ fit).symm]

theorem prepend {x d : Nat} (live : Immortal (iter F d x)) (legal : Blocks (trace x d)) :
    Immortal x := by
  intro H
  apply survivesTo_mono (show H≤d+(H+1) by omega)
  unfold SurvivesTo
  rw [trace_add]
  exact (OddDescent.glue _ legal _ (live _) (by simp [trace])).1

/-- Every legal word of the selected duration has an immortal realization.
All realizations meet the original orbit at one reset. -/
theorem forceAt {y t r c : Nat} (live : Immortal y) (late : 27500≤t) (even : t%2=0)
    (size : y.log2+t=r+5235) (top : iter F (t+314) y >>> (r+50)=iterR 50 c) :
    ∃ d, 32≤d ∧ d≤40 ∧ d%2=0 ∧ ∀ w : Word, Blocks w → w.length=d →
      ∃ Y, Y >>> (r+50)=iterR 50 c ∧ Immortal Y ∧ trace Y d=w ∧
        iter F d Y=iter F (t+314+d) y := by
  obtain ⟨j,hj,z,_⟩ := survivesTo_exists_reset_in_five_even_steps y ((t+346)/2) 1
    (by decide) (live _)
  let d := 32+2*j
  have h : 32≤d ∧ d≤40 ∧ d%2=0 := by unfold d;omega
  rw [show 2*((t+346)/2+j)=t+314+d by unfold d;omega] at z
  refine ⟨d,h.1,h.2.1,h.2.2,?_⟩
  intro w p len
  obtain ⟨Y,tr,e,a⟩ := rewind (t:=t+314) (q:=r+50) (nonzero live) (by omega)
    (by omega) h.2.1 w len
  exact ⟨Y,a.trans top,prepend (by rw [e];exact (atReset live z).2) (by rwa [tr]),tr,e⟩

theorem automatic {r b c Y : Nat} (tip : b∈tips) (fit : Fits b c)
    (head : Y >>> (r+50)=iterR 50 c) (imm : Immortal Y) :
    Many (r+5085) (r+5085+16) (r+5085+464) Y 869922706427835735 := by
  obtain ⟨h,mem,lift⟩ := full tip fit head
  obtain ⟨vs,vn,vl,vp⟩ := Basin.attain mem lift (imm 11) 8 (by decide)
  refine ⟨_,Nat.le_of_eq quota8.symm,vs,vn,vl,?_⟩
  intro x hx
  obtain ⟨low,high,eq,ok⟩ := vp x hx
  refine ⟨low,high,eq,prepend (by rw [eq];exact imm) ?_⟩
  have z : readBit x (r+5085+464-x.log2)=false := by
    unfold readBit;rw [eq];exact startZero (by decide) (imm 1)
  exact toBlocks (t:=0) (n:=r+5085+464-x.log2) (by simpa using ok)
    (startZero (by omega) ok) (by simpa using z)

theorem progression {y : Nat} (live : Immortal y) :
    ∃ b∈tips, ∃ c p, Fits b c ∧ p<16 ∧ ∀ r, y.log2+22265≤r → r%16=p →
    ∃ d Z, 32≤d ∧ d≤40 ∧ d%2=0 ∧ ∀ w : Word, Blocks w → w.length=d →
      ∃ Y, Y >>> (r+50)=iterR 50 c ∧ Immortal Y ∧ trace Y d=w ∧ iter F d Y=Z ∧
        Many (r+5085) (r+5085+16) (r+5085+464) Y 869922706427835735 := by
  obtain ⟨s,b,l,u,ev,tip,law⟩ := phase (nonzero live)
  obtain ⟨c,fit,_⟩ := fixed tip
  refine ⟨b,tip,c,(y.log2+s-5235)%16,fit,by omega,?_⟩
  intro r wide res
  let t := r+5235-y.log2
  have a : 27500≤t ∧ t%16=s%16 ∧ t%2=0 ∧ y.log2+t=r+5235 := by unfold t;omega
  have top := topAt (nonzero live) tip fit a.1 a.2.2.2 (law t (by omega) a.2.1)
  obtain ⟨d,lo,hi,e,f⟩ := forceAt live a.1 a.2.2.1 a.2.2.2 top
  refine ⟨d,iter F (t+314+d) y,lo,hi,e,?_⟩
  intro w legal len
  obtain ⟨Y,head,imm,tr,merge⟩ := f w legal len
  exact ⟨Y,head,imm,tr,merge,automatic tip fit head imm⟩

#print axioms fixed
#print axioms automatic
end CountLift.Header
