import ResetFiber
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Frame80 MixedClock Adjacent Rule30LateTwins
namespace ResetCount
set_option maxHeartbeats 3000000

def Row (i h d Y H x : Nat) := x.log2=i ∧ x >>> (i-99)=h ∧
    iter F d x=Y ∧ SurvivesTo x (d+H)

def Full (i h d Y H : Nat) := Batch (Row i h d Y H) (tally d)

theorem bound {i h d Y H n : Nat} (time : 11≤H) (zero : Y.testBit 0=false)
    (rows : Batch (Row i h d Y H) n) : n≤tally d :=
  cap rows (fun _ r => ⟨survivesTo_mono (by omega) r.2.2.2,r.2.2.1⟩) zero

def Lift (i h d Y : Nat) := ∀ w : Word, w.length=d →
    ∃ x, trace x d=w ∧ iter F d x=Y ∧ x >>> (i-99)=h

theorem realized {i h d Y H : Nat} (wide : 99≤i) (head : h∈reps)
    (lift : Lift i h d Y) (time : 1≤H) (live : SurvivesTo Y H)
    (w : Word) (blocks : Blocks w) (len : w.length=d) :
    ∃ x, Row i h d Y H x ∧ trace x d=w := by
  obtain ⟨x,tr,m,top⟩ := lift w len
  have sub : reps.all (fun v => decide (v ∈ HeadBand.s100)) = true := by decide +kernel
  have sz := size_of_head wide (u:=x) (by rw [top];exact of_decide_eq_true (List.all_eq_true.mp sub _ head))
  refine ⟨x,⟨sz.2,top,m,?_⟩,tr⟩
  unfold SurvivesTo
  rw [trace_add,tr,m]
  exact (OddDescent.glue w blocks _ live (by intro e; have := trace_length Y H; rw [e,List.length_nil] at this; omega)).1

theorem full {i h d Y H : Nat} (wide : 99≤i) (head : h∈reps)
    (lift : Lift i h d Y) (time : 1≤H) (live : SurvivesTo Y H) : Full i h d Y H := by
  apply collect (obs:=fun x => trace x d) (unique d)
  intro w mem
  exact realized wide head lift time live w (sound mem).1 (sound mem).2

theorem perCode {i h d Y H v : Nat} (wide : 99≤i) (head : h∈reps)
    (lift : Lift i h d Y) (time : 1≤H) (live : SurvivesTo Y H)
    (big : 80≤d) (mem : v∈Odd80.codes) :
    Batch (fun x => Row i h d Y H x ∧ x%2^80=v) (tally (d-74)) := by
  obtain ⟨w,hw,lw,init⟩ := Odd80.init mem
  apply collect (obs:=fun x => (trace x d).drop 74) (unique (d-74))
  intro b hb
  obtain ⟨ok,l⟩ := sound hb
  have choice : Blocks (past w++b) := Odd80.combine (by
    unfold past; rw [List.append_assoc]; exact .ten (.six hw)) ok
  obtain ⟨x,r,tr⟩ := realized wide head lift time live _ choice (by rw [List.length_append,lw,l];omega)
  refine ⟨x,⟨r,?_⟩,?_⟩
  · have take : b.take 6=block6 := by
      cases ok with
      | empty => simp at l; omega
      | six => rfl
      | ten => rfl
    have small : Odd80.codes.all (fun a => decide (a<2^80))=true := by decide +kernel
    refine Eq.trans ?_ (Nat.mod_eq_of_lt (of_decide_eq_true (List.all_eq_true.mp small _ mem)))
    apply (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mp
    rw [← trace_take x 80 d big,tr,List.take_append,lw,List.take_of_length_le (by omega : (past w).length≤80),init]
    exact congrArg (past w ++ ·) take
  rw [tr,← lw,List.drop_left]

def Packed (i h d Y H : Nat) := Full i h d Y H ∧
  ∀ v∈Odd80.codes, Batch (fun x => Row i h d Y H x ∧ x%2^80=v) (tally (d-74))

theorem pack {i h d Y H : Nat} (wide : 99≤i) (head : h∈reps)
    (lift : Lift i h d Y) (time : 1≤H) (live : SurvivesTo Y H)
    (big : 80≤d) : Packed i h d Y H :=
  ⟨full wide head lift time live,fun _ mem => perCode wide head lift time live big mem⟩
#print axioms pack
end ResetCount
