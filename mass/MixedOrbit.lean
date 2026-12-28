import MixedBand
import OuterWindow
import BasinWindow
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint FiniteTransfer Continuation
namespace CountLift.Header.Deep
set_option maxRecDepth 30000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 8192
theorem rewind {y t d q : Nat} (nz : y≠0) (late : 33000+120≤t+d)
    (width : q+5499=y.log2+t) (hi : d≤120)
    (w : Word) (len : w.length=d) :
    ∃ Y, trace Y d=w ∧ iter F d Y=iter F (t+d) y ∧
      Y >>> q=iter F t y >>> q := by
  let m := 120-d
  let a := t-m
  let r := y.log2+a-6999
  have pos : 33000≤a ∧ a+m=t ∧ m+d=120 := by unfold a m; omega
  have mem := MixedBand.ready.2 y nz a r pos.1 (by unfold r; omega)
  obtain ⟨p,_,law⟩ := List.any_eq_true.mp (List.all_eq_true.mp MixedBand.routes _ mem)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at law
  obtain ⟨x,tr,eq,ag⟩ := History.rewind p _ _ _ law.2 (List.replicate m false++w)
    (by rw [List.length_append,List.length_replicate,len,law.1];omega)
  rw [List.length_append,List.length_replicate,len,trace_add] at tr
  rw [List.length_append,List.length_replicate,len,← iter_F_add,
    show a+(m+d)=t+d by omega,iter_F_add] at eq
  have high : x >>> (r+1500)=iter F a y >>> (r+1500) := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight]
    exact ag _ (by omega)
  refine ⟨iter F m x,List.append_inj_right tr (by rw [trace_length,List.length_replicate]),eq,?_⟩
  rw [show q=r+1500+m by unfold r; omega,← pos.2.1,iter_F_add,iter_F_shiftRight,
      iter_F_shiftRight,high]

/-- Every legal word of the selected duration has an immortal realization.
All realizations meet the original orbit at one reset. -/
theorem forceAt {y t r c : Nat} (live : Immortal y) (late : 33000≤t) (even : t%2=0)
    (size : y.log2+t=r+5235) (top : iter F (t+314) y >>> (r+50)=iterR 50 c) :
    ∃ d, 112≤d ∧ d≤120 ∧ d%2=0 ∧ ∀ w : Word, Blocks w → w.length=d →
      ∃ Y, Y >>> (r+50)=iterR 50 c ∧ Immortal Y ∧ trace Y d=w ∧
        iter F d Y=iter F (t+314+d) y := by
  obtain ⟨j,hj,z,_⟩ := survivesTo_exists_reset_in_five_even_steps y ((t+426)/2) 1
    (by decide) (live _)
  let d := 112+2*j
  have h : 112≤d ∧ d≤120 ∧ d%2=0 := by unfold d;omega
  rw [show 2*((t+426)/2+j)=t+314+d by unfold d;omega] at z
  refine ⟨d,h.1,h.2.1,h.2.2,?_⟩
  intro w p len
  obtain ⟨Y,tr,e,a⟩ := rewind (t:=t+314) (q:=r+50) (nonzero live) (by omega)
    (by omega) h.2.1 w len
  exact ⟨Y,a.trans top,prepend (by rw [e];exact (atReset live z).2) (by rwa [tr]),tr,e⟩

theorem progression {y : Nat} (live : Immortal y) :
    ∃ b∈tips, ∃ c p, Fits b c ∧ p<16 ∧ ∀ r, y.log2+27765≤r → r%16=p →
    ∃ d Z, 112≤d ∧ d≤120 ∧ d%2=0 ∧ ∀ w : Word, Blocks w → w.length=d →
      ∃ Y, Y >>> (r+50)=iterR 50 c ∧ Immortal Y ∧ trace Y d=w ∧ iter F d Y=Z ∧
        Many (r+5085) (r+5085+16) (r+5085+464) Y 869922706427835735 := by
  obtain ⟨s,b,l,u,ev,tip,law⟩ := phase (nonzero live)
  obtain ⟨c,fit,_⟩ := fixed tip
  refine ⟨b,tip,c,(y.log2+s-5235)%16,fit,by omega,?_⟩
  intro r wide res
  let t := r+5235-y.log2
  have a : 33000≤t ∧ t%16=s%16 ∧ t%2=0 ∧ y.log2+t=r+5235 := by unfold t;omega
  have top := topAt (nonzero live) tip fit (by omega) a.2.2.2 (law t (by omega) a.2.1)
  obtain ⟨d,lo,hi,e,f⟩ := forceAt live a.1 a.2.2.1 a.2.2.2 top
  refine ⟨d,iter F (t+314+d) y,lo,hi,e,?_⟩
  intro w legal len
  obtain ⟨Y,head,imm,tr,merge⟩ := f w legal len
  exact ⟨Y,head,imm,tr,merge,automatic tip fit head imm⟩

end CountLift.Header.Deep
