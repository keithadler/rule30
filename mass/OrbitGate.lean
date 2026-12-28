import FixedFifth
import BandMarker
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier Endpoint Adjacent Frame80 FixedFifth
namespace Continuation
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 8192

def phaseHead (b : Nat) := if b=ChainBand.band[6]! then FifthBand.band[6]! else FifthBand.band[14]!
def marker (b : Nat) := iterR 264 (phaseHead b)

theorem heads {b : Nat} (tip : b∈tips) :
    phaseHead b∈FifthBand.band ∧ phaseHead b >>> 3060=b ∧
    phaseHead b >>> 2925∈deepTips ∧ marker b∈FifthBand.band ∧
    ∀ c∈FifthBand.band, c >>> 3060=b → c=phaseHead b := by
  have test : tips.all (fun v => decide (phaseHead v∈FifthBand.band ∧ phaseHead v >>> 3060=v ∧
      phaseHead v >>> 2925∈deepTips ∧ marker v∈FifthBand.band) &&
      FifthBand.band.all (fun c => decide (c >>> 3060=v → c=phaseHead v)))=true := by decide +kernel
  have h := List.all_eq_true.mp test _ tip
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  exact ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.1.2.2.2,h.2⟩

/-- r counts the free low bits of the row 24 ticks after the common reset. -/
def Gate (r b V : Nat) := iter F 24 V >>> r=marker b

theorem reaches {x t q b V : Nat} (nz : x≠0) (late : 22002≤t)
    (width : q+135+1799=x.log2+t) (band : iter F t x >>> (q+135)=b) (tip : b∈tips)
    (meet : iter F 24 V=iter F (t+264) x) : Gate (q-2661) b V := by
  let r := q-2925
  have m := FifthBand.ready.2 x nz t r (by omega) (by unfold r;omega)
  have a : iter F t x >>> r >>> 3060=b := by
    rw [← Nat.shiftRight_add,show r+3060=q+135 by unfold r;omega,band]
  have e := (heads tip).2.2.2.2 _ m a
  unfold Gate marker
  rw [meet,iter_F_add,show q-2661=r+264 by unfold r;omega,iter_F_shiftRight,e]

theorem stable {r b V : Nat} (tip : b∈tips) (g : Gate r b V) (t : Nat) (l : 24≤t) :
    iter F t V >>> (r+(t-24))∈FifthBand.band := by
  have closed : FifthBand.band.all (fun c => decide (R c∈FifthBand.band))=true := by decide +kernel
  have h (n : Nat) : iterR n (marker b)∈FifthBand.band := by
    induction n with
    | zero => exact (heads tip).2.2.2.1
    | succ n ih => rw [iterR_add]; exact of_decide_eq_true (List.all_eq_true.mp closed _ ih)
  have eq := iter_F_shiftRight (iter F 24 V) r (t-24)
  rw [← iter_F_add,Nat.add_sub_of_le l,show iter F 24 V >>> r=marker b from g] at eq
  rw [eq]
  exact h _

theorem any_word {r c Z : Nat} (mem : c∈FifthBand.band)
    (head : Z >>> (r+264)=iterR 264 c)
    (w : List Bool) (len : w.length=264) :
    ∃ y, trace y 264=w ∧ iter F 264 y=Z ∧ y >>> (r+2925)=c >>> 2925 := by
  let x := c <<< r
  have high : x >>> r=c := by simp [x]
  obtain ⟨p,_,law⟩ := List.any_eq_true.mp (List.all_eq_true.mp FifthBand.routes _ mem)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at law
  have agree : History.Agree Z (iter F w.length x) (r+w.length) := by
    rw [len]
    have eq : Z >>> (r+264)=iter F 264 x >>> (r+264) := by
      rw [iter_F_shiftRight,high,head]
    intro i h
    have e := congrArg (fun u : Nat => u.testBit (i-(r+264))) eq
    simp only [Nat.testBit_shiftRight,Nat.add_sub_of_le h] at e
    exact e
  rw [← high] at law
  obtain ⟨y,t,e,a⟩ := History.flexible p x r 2925 law.2 w (len.trans law.1.symm) Z agree
  rw [len] at t e
  refine ⟨y,t,e,?_⟩
  rw [← high,← Nat.shiftRight_add]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight]
  exact a _ (by omega)

/-- No predecessor search is required once the 24-tick band matches. -/
theorem all_traces {r b V : Nat} (wide : 264≤r) (tip : b∈tips) (g : Gate r b V)
    (u : List Bool) (len : u.length=240) :
    ∃ Y, Locked (r+2661+135) b Y ∧ trace Y 240=u ∧ iter F 240 Y=V := by
  have h := heads tip
  have a : iter F 24 V >>> (r-264+264)=iterR 264 (phaseHead b) := by
    rw [Nat.sub_add_cancel wide];exact g
  obtain ⟨y,t,e,p⟩ := any_word h.1 a (u++trace V 24) (by rw [List.length_append,len,trace_length])
  rw [show 264=240+24 by decide,trace_add] at t
  rw [show 264=240+24 by decide,iter_F_add] at e
  rw [show r-264+2925=r+2661 by omega] at p
  refine ⟨y,⟨?_,?_⟩,List.append_inj_left t (by rw [trace_length,len]),?_⟩
  · rw [Nat.shiftRight_add,p,← Nat.shiftRight_add];exact h.2.1
  · rw [Nat.add_sub_cancel,p];exact h.2.2.1
  exact (iter_F_and_trace_injective_on_seeds.2 24 _ _).mp
    ⟨e,List.append_inj_right t (by rw [trace_length,len])⟩

theorem automatic {r b V : Nat} (wide : 264≤r) (tip : b∈tips) (g : Gate r b V) :
    Full (r+2661) b V ∧ Fan (r+2661) b V ∧ SixMerge.Six (r+2693) b V := by
  have h : Full (r+2661) b V := fun u _ => all_traces wide tip g u
  exact ⟨h,fan h,shifted tip h⟩
#print axioms reaches
#print axioms stable
#print axioms automatic
end Continuation
