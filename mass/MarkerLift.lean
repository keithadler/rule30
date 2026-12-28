import MarkerBand
import LateWindow
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80
open Endpoint WaveReturn
open FiniteTransfer
namespace MarkerLift
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 8192
theorem rewind {y t d q : Nat} (nz : y≠0) (late : 24938+50≤t+d)
    (width : q+4859=y.log2+t) (hi : d≤50)
    (w : Word) (len : w.length=d) :
    ∃ Y, trace Y d=w ∧ iter F d Y=iter F (t+d) y ∧
      Y >>> q=iter F t y >>> q := by
  let m := 50-d
  let a := t-m
  let r := y.log2+a-5499
  have pos : 24938≤a ∧ a+m=t ∧ m+d=50 := by unfold a m; omega
  have mem := MarkerBand.ready.2 y nz a r pos.1 (by unfold r; omega)
  obtain ⟨p,_,law⟩ := List.any_eq_true.mp (List.all_eq_true.mp MarkerBand.routes _ mem)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at law
  obtain ⟨x,tr,eq,ag⟩ := History.rewind p _ _ _ law.2 (List.replicate m false++w)
    (by rw [List.length_append,List.length_replicate,len,law.1];omega)
  rw [List.length_append,List.length_replicate,len,trace_add] at tr
  rw [List.length_append,List.length_replicate,len,← iter_F_add,
    show a+(m+d)=t+d by omega,iter_F_add] at eq
  have high : x >>> (r+640)=iter F a y >>> (r+640) := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight]
    exact ag _ (by omega)
  refine ⟨iter F m x,List.append_inj_right tr (by rw [trace_length,List.length_replicate]),eq,?_⟩
  rw [show q=r+640+m by unfold r; omega,← pos.2.1,iter_F_add,iter_F_shiftRight,
      iter_F_shiftRight,high]

open Continuation

theorem marker_cycle {b : Nat} (tip : b∈tips) (n : Nat) :
    iterR (16*n) (marker b)=marker b := by
  have test : FifthBand.band.all (fun c => decide (iterR 16 c=c))=true := by decide +kernel
  have one := of_decide_eq_true (List.all_eq_true.mp test _ (heads tip).2.2.2.1)
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,iterR_add,ih,one]

theorem shift {r b V a : Nat} (tip : b∈tips) (g : Gate r b V)
    (late : 24946≤a) (phase : a%16=0) (nz : V≠0) :
    iter F (24+a) V >>> (r+a)=marker b ∧ r+a+4859=V.log2+(24+a) := by
  have high : iter F (24+a) V >>> (r+a)=marker b := by
    rw [iter_F_add,iter_F_shiftRight,show iter F 24 V >>> r=marker b from g,
      show a=16*(a/16) by omega,marker_cycle tip]
  have first := FifthBand.ready.2 V nz (24+a) (V.log2+(24+a)-4859) (by omega) (by omega)
  have other : iter F (24+a) V >>> (r+a) ∈ FifthBand.band := by
    rw [high]; exact (heads tip).2.2.2.1
  refine ⟨high,?_⟩
  rcases Nat.le_total (r+a) (V.log2+(24+a)-4859) with l|l
  · have := (decode other first l rfl).1;omega
  · have := (decode first other l rfl).1;omega

/-- Every legal 26-tick block reaches the very same row; this is finite transfer. -/
def Complete (r b Y : Nat) := ∀ w : Word, Blocks w → w.length=26 →
  ∃ Z, Z >>> r=marker b ∧ trace Z 26=w ∧ iter F 26 Z=Y

theorem transfer {r b V a H : Nat} (tip : b∈tips) (g : Gate r b V)
    (late : 24946≤a) (phase : a%16=0)
    (live : SurvivesTo V (24+a+50+(H+1))) :
    ∃ Y, Complete (r+a) b Y ∧ SurvivesTo Y H ∧
      ∃ d, 16≤d ∧ d≤24 ∧ iter F d Y=iter F (24+a+26+d) V := by
  have nz : V≠0 := by
    intro eq
    have small : SurvivesTo V 2 := survivesTo_mono (by omega) live
    rw [eq] at small
    exact (by decide +kernel : ¬SurvivesTo 0 2) small
  obtain ⟨head,width⟩ := shift tip g late phase nz
  obtain ⟨i,hi,z,s⟩ := survivesTo_exists_reset_in_five_even_steps V ((24+a+42)/2) (H+1)
    (by omega) (survivesTo_mono (by omega) live)
  let d := 16+2*i
  have bounds : 16≤d ∧ d≤24 ∧ d%2=0 := by unfold d;omega
  rw [show 2*((24+a+42)/2+i)=24+a+26+d by unfold d;omega] at s
  obtain ⟨v,hv,len,_⟩ := fill_even (n:=d) (by omega) (by omega)
  have lift (w : Word) (l : w.length=26) :
      ∃ Z, Z >>> (r+a)=marker b ∧ trace Z 26=w ∧
        iter F d (iter F 26 Z)=iter F (24+a+26+d) V ∧ trace (iter F 26 Z) d=v := by
    obtain ⟨Z,tr,m,h⟩ := rewind (d:=26+d) nz (by omega) width (by omega)
      (w++v) (by rw [List.length_append,l,len])
    rw [trace_add] at tr
    rw [← Nat.add_assoc (24+a) 26 d] at m
    exact ⟨Z,h.trans head,List.append_inj_left tr (by rw [trace_length,l]),
      by rw [← iter_F_add];exact m,List.append_inj_right tr (by rw [trace_length,l])⟩
  obtain ⟨X,_,_,meet,hist⟩ := lift _ (JointThird.legal 0).2
  refine ⟨iter F 26 X,?_,?_,d,bounds.1,bounds.2.1,meet⟩
  · intro w _ l
    obtain ⟨Y,h,tr,m,k⟩ := lift w l
    exact ⟨Y,h,tr,(iter_F_and_trace_injective_on_seeds.2 d _ _).mp
      ⟨m.trans meet.symm,k.trans hist.symm⟩⟩
  apply survivesTo_mono (show H≤d+(H+1) by omega)
  unfold SurvivesTo
  rw [trace_add,hist,meet]
  exact (OddDescent.glue _ hv _ s.1 (by simp [trace])).1
#print axioms transfer

def width (p m : Nat) := run (m+1)+26+(p+2)%16

theorem bounds (p m : Nat) (hp : p<16) :
    m+337≤width p m ∧ width p m%16=p ∧
    run (m+1)+52≤width p m+26 ∧ width p m+26≤run (m+1)+67 := by
  unfold width run
  simp only [show (2:Nat)^88=309485009821345068724781056 by decide]
  omega

/-- Arbitrary choices before the reset at tick 50 do not affect this deadline. -/
theorem after_two {p m b Z : Nat} (hp : p<16) (tip : b∈tips)
    (head : Z >>> width p m=marker b) (live : SurvivesTo (iter F 26 Z) (run (m+1)+88)) :
    FirstTen.NextTen (iter F 26 Z) (run (m+1)) := by
  have h := bounds p m hp
  have band : iter F 26 Z >>> (width p m+26)∈FifthBand.band := by
    rw [iter_F_shiftRight,head]
    have cert : FifthBand.band.all (fun u => decide (iterR 26 u∈FifthBand.band))=true :=
      by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp cert _ (heads tip).2.2.2.1)
  apply FixedFifth.need (survivesTo_mono (by omega) live)
  intro same _
  exact all_phases (m:=m+1) (r:=width p m+26) (by omega) (by omega) band same live

def fixedWord := JointThird.tail26 0

theorem fixedWord_valid : Blocks fixedWord ∧ fixedWord.length=26 := JointThird.legal 0

/-- One clock state and one fixed 26-observation prefix. -/
def Reject (p m b H : Nat) := ∀ Z, Z >>> width p m=marker b →
    trace Z 26=fixedWord → FirstTen.NextTen (iter F 26 Z) (run (m+1)) →
    ¬SurvivesTo (iter F 26 Z) H

theorem propagate {p m b H r : Nat} (hp : p<16) (tip : b∈tips)
    (res : r%16=p) (le : r+24946≤width p m) (test : Reject p m b H) :
    Stops r b (24+(width p m-r)+50+(max H (run (m+1)+88)+1)) := by
  intro V g live
  obtain ⟨Y,f,l,_⟩ := transfer (a:=width p m-r) tip g (by omega)
    (by have := bounds p m hp;omega) live
  rw [Nat.add_sub_of_le (by omega : r≤width p m)] at f
  obtain ⟨Z,h,tr,e⟩ := f _ fixedWord_valid.1 fixedWord_valid.2
  rw [← e] at l
  exact test Z h tr (after_two hp tip h (survivesTo_mono (by omega) l))
    (survivesTo_mono (by omega) l)

theorem mass_iff : MassDiverges ↔ ∀ b∈tips, ∀ p, p<16 → ∀ M,
    ∃ m H, M≤m ∧ Reject p m b H := by
  constructor
  · intro md b tip p hp M
    let r := width p M
    obtain ⟨H,ok⟩ := FiniteTransfer.stabilize ((marker b+1)*2^r)
    refine ⟨M,H+1,Nat.le_refl _,?_⟩
    intro Z head tr _ live
    rw [Nat.shiftRight_eq_div_pow] at head
    have small : Z<(marker b+1)*2^r :=
      (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mp (by unfold r;rw [head];omega)
    obtain ⟨T,dead⟩ := finite_seeds_terminate_iff_mass_diverges.mpr md Z
    apply dead
    apply ok Z small _ T
    apply survivesTo_mono (show H≤26+(H+1) by omega)
    unfold SurvivesTo
    rw [trace_add,tr]
    exact (OddDescent.glue _ fixedWord_valid.1 _ live (by simp [trace])).1
  intro tests
  apply Continuation.mass_iff.mpr
  intro b tip p hp M
  let r := 16*M+p
  obtain ⟨m,H,l,test⟩ := tests b tip p hp (r+24946)
  have h := bounds p m hp
  exact ⟨r,_,by unfold r;omega,by unfold r;omega,
    propagate hp tip (by unfold r;omega) (by omega) test⟩
#print axioms after_two
#print axioms propagate
#print axioms mass_iff
end MarkerLift
