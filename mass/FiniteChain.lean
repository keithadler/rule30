import FiniteOrbit
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Frame80 MixedClock Adjacent
namespace FiniteRun
set_option maxHeartbeats 3000000

theorem frame {x i h v t H d : Nat} {w b : List Bool} {Y : Nat}
    (wide : 99≤i) (head : h∈reps) (mem : v∈Odd80.codes)
    (hw : Blocks w) (lw : (past w).length=74) (init : trace v 80=past w++block6)
    (hb : Blocks b) (_lb : b.length=d-74) (take : b.take 6=block6) (lo : 90≤d)
    (tr : trace x d=past w++b) (m : iter F d x=iter F t Y)
    (top : x >>> (i-99)=h) (ok : SurvivesTo (iter F t Y) (H-d+1)) :
    FrameTo i h v x H := by
  have sub : reps.all (fun a => decide (a∈HeadBand.s100))=true := by decide +kernel
  obtain ⟨nz,k⟩ := size_of_head wide (u:=x)
    (by rw [top]; exact of_decide_eq_true (List.all_eq_true.mp sub _ head))
  have te := trace_take x 80 d (by omega)
  rw [tr,List.take_append,lw,List.take_of_length_le (by omega : (past w).length≤80),
    show 80-74=6 by decide,take,← init] at te
  have low := (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mp te.symm
  rw [Nat.mod_eq_of_lt (Odd80.codeFacts.2.2 v mem).1] at low
  refine ⟨nz,k,top,low,survivesTo_mono (show H≤d+(H-d+1) by omega) ?_⟩
  unfold SurvivesTo
  rw [trace_add,tr,m,show past w++b=past (w++b) by simp [past,List.append_assoc]]
  unfold past
  rw [List.append_assoc block10 block6]
  exact (OddDescent.glue _ (.ten (.six (Odd80.combine hw hb))) _ ok (by simp [trace])).1

theorem next_live {y L t H : Nat} (ok : SurvivesTo y L) (par : t%2=0)
    (room : t+(H+1)≤L) (z : readBit y t=false) : SurvivesTo (iter F t y) (H+1) := by
  have r := survivesTo_shift_at_even_zero y (t/2) (H+1) (survivesTo_mono (by omega) ok)
  rw [show 2*(t/2)=t by omega] at r
  exact (r z).1

def horizon (H n : Nat) := max H 124 + 8*n

def Realized (i h N H Y : Nat) :=
  ∀ u, u≤N → ∀ v∈Odd80.codes, ∃ x z,
    FrameTo (i+8*u) h v x (horizon H (N-u)) ∧ FrameTo (i+16+8*u) h v z (horizon H (N-u)) ∧
    SplitAt x z (100+8*(N-u)) ∧
    iter F 98 x=iter F (8*u+98-delay N) Y ∧
    iter F 98 z=iter F (8*u+114-delay N) Y

theorem realize {h i N H Y L : Nat} {tail : List Bool}
    (head : h∈reps) (wide : 1209≤i) (orbit : Orbit i h N Y)
    (eq : trace Y L=(run tail N++[false]).take L) (ok : SurvivesTo Y L)
    (room : max H 124+8*N≤L+75) : Realized i h N H Y := by
  intro u le v mem
  let n := N-u
  let d := delay n
  have rg := delay_range N
  have rd : 92≤d ∧ d≤94 ∧ d%2=0 := delay_range n
  obtain ⟨pre,len,r⟩ := suffix tail N u le
  let t := pre.length
  change t+delay N=8*u+d at len
  obtain ⟨p,q,a,b,l,f,w,g⟩ := fork tail n
  have size : p.length=100+8*n-d := l
  have e1 : trace (iter F t Y) (p.length+1)=p++[false] := by
    have re : run tail N++[false]=pre++(p++(false::(a++[false]))) := by
      rw [r,w];simp [List.append_assoc]
    rw [segment eq pre _ rfl re (by unfold t n at *; omega),List.take_append,
       List.take_of_length_le (by omega : p.length≤p.length+1),Nat.add_sub_cancel_left]
    rfl
  have e2 : trace (iter F (t+16) Y) (p.length+1)=p++[true] := by
    have re : run tail N++[false]=(pre++q)++(p++(true::(b++[false]))) := by
      rw [r,g];simp [List.append_assoc]
    rw [segment eq (pre++q) _ (by rw [List.length_append,f]) re
      (by unfold n at *; omega),List.take_append,
       List.take_of_length_le (by omega : p.length≤p.length+1),Nat.add_sub_cancel_left]
    rfl
  have zero : readBit Y t=false := by
    have e : (run tail n).take 1=[false] := by
      cases n with
      | zero => rfl
      | succ k =>
        rw [run,lead]
        split <;> rfl
    have re : run tail N++[false]=pre++(run tail n++[false]) := by rw [r,List.append_assoc]
    have l' : 1≤(run tail n).length := by rw [w,List.length_append];omega
    have f1 := segment eq pre (run tail n++[false]) (t:=t) rfl re (H:=1) (by omega)
    rw [List.take_append,show 1-(run tail n).length=0 by omega,e] at f1
    exact (List.cons.inj f1).1
  have zero' : readBit Y (t+16)=false := by
    have pos : 1≤p.length := by omega
    have a1 := trace_take (iter F t Y) 1 (p.length+1) (by omega)
    have a2 := trace_take (iter F (t+16) Y) 1 (p.length+1) (by omega)
    rw [e1,List.take_append,show 1-p.length=0 by omega] at a1
    rw [e2,List.take_append,show 1-p.length=0 by omega] at a2
    have z := a2.symm.trans a1
    exact (List.cons.inj z).1.trans zero
  obtain ⟨w0,hw,lw,init⟩ := Odd80.init mem
  obtain ⟨b0,hb,lb,take⟩ := fill_even (n:=d-74) (by omega) (by omega)
  have len0 : (past w0++b0).length=d := by rw [List.length_append,lw,lb];omega
  obtain ⟨x,tx,mx,hx⟩ := lift head wide orbit (u:=u) (t:=t) (by omega)
    (by omega) (by omega) _ len0
  obtain ⟨z,tz,mz,hz⟩ := lift head wide orbit (u:=u+2) (t:=t+16) (by omega)
    (by omega) (by omega) _ len0
  rw [show i+8*(u+2)=i+16+8*u by omega] at hz
  refine ⟨x,z,frame (by omega) head mem hw lw init hb lb take (by omega) tx mx hx
    (next_live ok (by omega) (by unfold horizon;omega) zero),
    frame (by omega) head mem hw lw init hb lb take (by omega) tz mz hz
    (next_live ok (by omega) (by unfold horizon;omega) zero'),?_,?_,?_⟩
  · have eqx : trace x (d+p.length+1)=(past w0++b0++p)++[false] := by
      rw [Nat.add_assoc,trace_add,tx,mx,e1,List.append_assoc (past w0++b0)]
    have eqz : trace z (d+p.length+1)=(past w0++b0++p)++[true] := by
      rw [Nat.add_assoc,trace_add,tz,mz,e2,List.append_assoc (past w0++b0)]
    rw [trace_add x (d+p.length),trace] at eqx
    rw [trace_add z (d+p.length),trace] at eqz
    have sx : (trace x (d+p.length)).length=(past w0++b0++p).length :=
      by rw [trace_length,List.length_append,len0]
    have sz : (trace z (d+p.length)).length=(past w0++b0++p).length :=
      by rw [trace_length,List.length_append,len0]
    rw [show 100+8*(N-u)=d+p.length by unfold n at size; omega]
    apply spatial
    · exact (List.append_inj_left eqx sx).trans (List.append_inj_left eqz sz).symm
    exact fun e => Bool.false_ne_true (((List.cons.inj (List.append_inj_right eqx sx)).1.symm.trans e).trans
      (List.cons.inj (List.append_inj_right eqz sz)).1)
  · rw [show 98=d+(98-d) by omega,iter_F_add,mx,← iter_F_add]; congr 1;omega
  · rw [show 98=d+(98-d) by omega,iter_F_add,mz,← iter_F_add]; congr 1;omega
end FiniteRun
