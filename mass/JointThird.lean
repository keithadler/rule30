import PairedFull
import ThirdBand
import SecondTen
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80
open Endpoint WaveReturn
open FiniteTransfer
namespace JointThird
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 8192
theorem rewind {y t d q : Nat} (nz : y≠0) (late : 20138+232≤t+d)
    (width : q+1934=y.log2+t) (hi : d≤232)
    (w : Word) (len : w.length=d) :
    ∃ Y, trace Y d=w ∧ iter F d Y=iter F (t+d) y ∧
      Y >>> q=iter F t y >>> q := by
  let m := 232-d
  let a := t-m
  let r := y.log2+a-4459
  have pos : 20138≤a ∧ a+m=t ∧ m+d=232 := by unfold a m; omega
  have mem := ThirdBand.ready.2 y nz a r pos.1 (by unfold r; omega)
  obtain ⟨p,_,law⟩ := List.any_eq_true.mp (List.all_eq_true.mp ThirdBand.routes _ mem)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at law
  obtain ⟨x,tr,eq,ag⟩ := History.rewind p _ _ _ law.2 (List.replicate m false++w)
    (by rw [List.length_append,List.length_replicate,len,law.1];omega)
  rw [List.length_append,List.length_replicate,len,trace_add] at tr
  rw [List.length_append,List.length_replicate,len,← iter_F_add,
    show a+(m+d)=t+d by omega,iter_F_add] at eq
  have high : x >>> (r+2525)=iter F a y >>> (r+2525) := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight]
    exact ag _ (by omega)
  refine ⟨iter F m x,List.append_inj_right tr (by rw [trace_length,List.length_replicate]),eq,?_⟩
  rw [show q=r+2525+m by unfold r; omega,← pos.2.1,iter_F_add,iter_F_shiftRight,
      iter_F_shiftRight,high]

theorem recover {y t q b j : Nat} (nz : y ≠ 0) (late : 20146≤t)
    (width : q+1799=y.log2+t) (band : iter F t y >>> q=b) (tip : b∈tips)
    (small : j<5) (w : Word) (len : w.length=224+2*j) :
    ∃ Y, trace Y (224+2*j)=w ∧ iter F (224+2*j) Y=iter F (t+(224+2*j)) y ∧
      Locked q b Y := by
  let r := q-2660
  have a : r+2660=q := by unfold r; omega
  have m := ThirdBand.ready.2 y nz t r (by omega) (by omega)
  have law := List.all_eq_true.mp ThirdBand.tips_ok _ m
  simp only [Bool.or_eq_true,decide_eq_true_eq] at law
  have top : iter F t y >>> r >>> 2660=b := by rw [← Nat.shiftRight_add,a,band]
  have deep := law.resolve_left (fun ne => ne (top.symm ▸ tip))
  obtain ⟨Y,tr,e,g⟩ := rewind (t:=t) (d:=224+2*j) (q:=q-135) nz (by omega) (by omega) (by omega) w len
  refine ⟨Y,tr,e,?_,?_⟩
  · have eq := congrArg (fun n : Nat => n >>> 135) g
    simp only [← Nat.shiftRight_add,show q-135+135=q by omega,band] at eq
    exact eq
  · rw [g,show q-135=r+2525 by omega,Nat.shiftRight_add]
    exact deep

theorem common {y t q b : Nat} (live : Immortal y) (late : 20146≤t)
    (even : t%2=0) (width : q+1799=y.log2+t) (band : iter F t y >>> q=b) (tip : b∈tips) :
    ∃ d Z, 224≤d ∧ d≤232 ∧ d%2=0 ∧ Immortal Z ∧ Z=iter F (t+d) y ∧
      ∀ w : Word, w.length=d → ∃ Y, trace Y d=w ∧ iter F d Y=Z ∧ Locked q b Y := by
  obtain ⟨j,hj,z,_⟩ := survivesTo_exists_reset_in_five_even_steps y ((t+224)/2) 1
    (by omega) (live _)
  rw [show 2*((t+224)/2+j)=t+(224+2*j) by omega] at z
  exact ⟨224+2*j,_,by omega,by omega,by omega,(atReset live (t:=t+(224+2*j)) z).2,
    rfl,recover (nonzero live) late width band tip hj⟩

def Full (q b Z : Nat) := ∀ u : Word, Blocks u → u.length=208 →
  ∃ y, Locked (q+135) b y ∧ trace y 208=u ∧ iter F 208 y=Z

theorem full {y t q b : Nat} (live : Immortal y) (late : 20146≤t)
    (even : t%2=0) (width : q+135+1799=y.log2+t)
    (band : iter F t y >>> (q+135)=b) (tip : b∈tips) :
    ∃ Z, Immortal Z ∧ Full q b Z := by
  obtain ⟨d,U,lo,hi,e,s,_,all⟩ := common live late even width band tip
  obtain ⟨v,hv,len,_⟩ := fill_even (n:=d-208) (by omega) (by omega)
  have lift (u : Word) (l : u.length=208) :
      ∃ Y, Locked (q+135) b Y ∧ trace Y 208=u ∧
        iter F (d-208) (iter F 208 Y)=U ∧ trace (iter F 208 Y) (d-208)=v := by
    obtain ⟨Y,tr,m,h⟩ := all (u++v) (by rw [List.length_append,len,l];omega)
    have g := congrArg (List.take 208) tr
    rw [trace_take _ _ _ (by omega),List.take_append,l,Nat.sub_self,List.take_zero,List.append_nil,
      List.take_of_length_le (by omega : u.length≤208)] at g
    have eq : 208+(d-208)=d := by omega
    refine ⟨Y,h,g,by rw [← iter_F_add,eq,m],?_⟩
    apply List.append_cancel_left (as:=u)
    conv => lhs; lhs; rw [← g]
    rw [← trace_add,eq,tr]
  obtain ⟨X,_,_,meet,hist⟩ := lift (sixes 33 ++ block10) (by decide +kernel : (sixes 33 ++ block10).length=208)
  let Z := iter F 208 X
  refine ⟨Z,?_,?_⟩
  · intro H
    apply survivesTo_mono (show H≤d-208+(H+1) by omega)
    unfold SurvivesTo Z
    rw [trace_add,hist,meet]
    exact (OddDescent.glue _ hv _ (s _) (by simp [trace])).1
  intro u _ l
  obtain ⟨Y,h,tr,m,k⟩ := lift u l
  exact ⟨Y,h,tr,(iter_F_and_trace_injective_on_seeds.2 (d-208) _ _).mp
    ⟨m.trans meet.symm,k.trans hist.symm⟩⟩

/-- Three orderings of the two tens and one six between ticks 182 and 208. -/
def tail26 (i : Fin 3) : Word :=
  if i=0 then block10 ++ (block10 ++ block6)
  else if i=1 then block10 ++ (block6 ++ block10)
  else block6 ++ (block10 ++ block10)

theorem legal (i : Fin 3) : Blocks (tail26 i) ∧ (tail26 i).length=26 := by
  unfold tail26
  split
  · exact ⟨.ten (.ten (.six .empty)),rfl⟩
  split
  · exact ⟨.ten (.six (.ten .empty)),rfl⟩
  · exact ⟨.six (.ten (.ten .empty)),rfl⟩

def thirdStart (i : Fin 3) : Nat := if i=2 then 6 else 0
def fourthStart (i : Fin 3) : Nat := if i=0 then 10 else 16

theorem positions {i : Fin 3} {z : Nat} (tr : trace z 26=tail26 i) :
    (∀ j, j<thirdStart i+6 → readBit z j=Repeat84.clock j) ∧
    readBit z (thirdStart i)=false ∧ MixedClock.gap z (thirdStart i)=10 ∧
    readBit z (fourthStart i)=false ∧ MixedClock.gap z (fourthStart i)=10 := by
  have cert : ∀ k : Fin 3,
      (List.range (thirdStart k+6)).all (fun j => decide ((tail26 k)[j]?=some (Repeat84.clock j)))=true ∧
      (tail26 k)[thirdStart k]?=some false ∧ (tail26 k)[thirdStart k+6]?=some true ∧
      (tail26 k)[fourthStart k]?=some false ∧ (tail26 k)[fourthStart k+6]?=some true := by
    decide +kernel
  have get (j : Nat) (h : j<26) : (tail26 i)[j]?=some (readBit z j) := by
    rw [← tr,List.getElem?_eq_getElem (by rw [trace_length];omega),trace_getElem _ _ _ h]
    rfl
  have lim : thirdStart i≤6 ∧ fourthStart i≤16 := by
    unfold thirdStart fourthStart; split <;> split <;> decide
  obtain ⟨all,a,b,c,d⟩ := cert i
  rw [get _ (by omega),Option.some.injEq] at a b c d
  refine ⟨?_,a,by unfold MixedClock.gap; rw [b];rfl,c,by unfold MixedClock.gap; rw [d];rfl⟩
  intro j h
  have e := of_decide_eq_true (List.all_eq_true.mp all j (List.mem_range.mpr h))
  rwa [get _ (by omega),Option.some.injEq] at e

abbrev Full182 := Paired.Full

private theorem baseValid : Blocks (SecondTen.pairWord true) ∧
    (SecondTen.pairWord true).length=182 :=
  ⟨Odd80.combine (blocks 26) (.ten (.six (.ten .empty))), by decide +kernel⟩

/-- Each of the three continuations has every legal 182-tick history.
All three reach one and the same row after the next 26 ticks. -/
def Joint (q b U : Nat) := ∀ i : Fin 3, ∃ z, Full182 q b z ∧
  trace z 26=tail26 i ∧ iter F 26 z=U

theorem joint {q b U : Nat} (f : Full q b U) : Joint q b U := by
  intro i
  have lift (u : Word) (hu : Blocks u) (l : u.length=182) :
      ∃ Y, Locked (q+135) b Y ∧ trace Y 182=u ∧
        iter F 26 (iter F 182 Y)=U ∧ trace (iter F 182 Y) 26=tail26 i := by
    obtain ⟨Y,h,tr,m⟩ := f _ (Odd80.combine hu (legal i).1)
      (by rw [List.length_append,l,(legal i).2])
    rw [show 208=182+26 by decide,trace_add] at tr
    refine ⟨Y,h,List.append_inj_left tr (by rw [trace_length,l]),by rw [← iter_F_add];exact m,
      List.append_inj_right tr (by rw [trace_length,l])⟩
  obtain ⟨X,_,_,meet,hist⟩ := lift _ baseValid.1 baseValid.2
  refine ⟨iter F 182 X,?_,hist,meet⟩
  intro u hu l
  obtain ⟨Y,h,tr,m,k⟩ := lift u hu l
  exact ⟨Y,h,tr,(iter_F_and_trace_injective_on_seeds.2 26 _ _).mp
    ⟨m.trans meet.symm,k.trans hist.symm⟩⟩

theorem forced {y t q b : Nat} (live : Immortal y) (late : 20146≤t)
    (even : t%2=0) (width : q+135+1799=y.log2+t)
    (band : iter F t y >>> (q+135)=b) (tip : b∈tips) :
    ∃ U, Immortal U ∧ Joint q b U := by
  obtain ⟨U,h,f⟩ := full live late even width band tip
  exact ⟨U,h,joint f⟩

theorem mass_iff : MassDiverges ↔ ∀ b∈tips, ∀ p, p<16 → ∀ M,
    ∃ q H, M≤q ∧ q%16=p ∧ ∀ U, SurvivesTo U H → ¬Joint q b U := by
  constructor
  · intro md b _ p hp M
    let q := 16*M+p
    obtain ⟨H,ok⟩ := stabilize ((b+1)*2^(q+135))
    refine ⟨q,H+1,by unfold q;omega,by unfold q;omega,?_⟩
    intro U s jointU
    obtain ⟨z,f,t,e⟩ := jointU 0
    obtain ⟨y,band,tr,eq⟩ := f _ baseValid.1 baseValid.2
    have top := band.1
    rw [Nat.shiftRight_eq_div_pow] at top
    have small : y<(b+1)*2^(q+135) :=
      (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mp (by omega)
    obtain ⟨T,dead⟩ := finite_seeds_terminate_iff_mass_diverges.mpr md y
    apply dead
    apply ok y small _ T
    apply survivesTo_mono (show H≤182+(26+(H+1)) by omega)
    unfold SurvivesTo
    rw [trace_add,tr,eq]
    have hs : SurvivesTo z (26+(H+1)) := by
      unfold SurvivesTo
      rw [trace_add,t,e]
      exact (OddDescent.glue _ (legal 0).1 _ s (by simp [trace])).1
    exact (OddDescent.glue _ baseValid.1 _ hs (by simp [trace])).1
  intro tests
  apply finite_seeds_terminate_iff_mass_diverges.mp
  intro x
  apply Classical.byContradiction
  intro bad
  have live : Immortal x := fun H => Classical.byContradiction (fun e => bad ⟨H,e⟩)
  obtain ⟨s,b,lo,hi,even,tip,a⟩ := Endpoint.phase (nonzero live)
  obtain ⟨q,H,l,p,test⟩ := tests b tip ((x.log2+s-1799+9)%16) (by omega) (x.log2+s+20146)
  let t := q+135+1799-x.log2
  have band : iter F t x >>> (q+135)=b := by
    have g := a t (by unfold t;omega) (by unfold t;omega)
    rwa [show x.log2+t-1799=q+135 by unfold t;omega] at g
  obtain ⟨U,h,j⟩ := forced live (by unfold t;omega) (by unfold t;omega)
    (by unfold t;omega) band tip
  exact test U (h H) j
/-- Last distinguishing observation for the three 26-tick continuations. -/
def lastDiff (i j : Fin 3) := if i=0 ∨ j=0 then 20 else 10

theorem merge {i j : Fin 3} {x y : Nat} (ne : i≠j) (tx : trace x 26=tail26 i)
    (ty : trace y 26=tail26 j) (commonEnd : iter F 26 x=iter F 26 y) :
    iter F (lastDiff i j) x≠iter F (lastDiff i j) y ∧
    iter F (lastDiff i j+1) x=iter F (lastDiff i j+1) y := by
  have cert : ∀ a b : Fin 3, a≠b →
      (tail26 a).drop (lastDiff a b) ≠ (tail26 b).drop (lastDiff a b) ∧
      (tail26 a).drop (lastDiff a b+1) = (tail26 b).drop (lastDiff a b+1) := by
    decide +kernel
  have tail (t : Nat) (ht : t≤26) (z : Nat) :
      trace (iter F t z) (26-t)=(trace z 26).drop t := by
    conv => rhs;rw [← Nat.add_sub_of_le ht,trace_add,List.drop_append_of_le_length
      (by rw [trace_length];omega),List.drop_eq_nil_of_le (by rw [trace_length]; omega),List.nil_append]
  have h : lastDiff i j+1≤26 := by unfold lastDiff; split <;> decide
  obtain ⟨diff,same⟩ := cert i j ne
  constructor
  · intro e
    apply diff
    rw [← tx,← ty,← tail _ (by omega),← tail _ (by omega),e]
  apply (iter_F_and_trace_injective_on_seeds.2 (26-(lastDiff i j+1)) _ _).mp
  constructor
  · rw [← iter_F_add,← iter_F_add,Nat.add_sub_of_le h,commonEnd]
  rw [tail _ h,tail _ h,tx,ty,same]

#print axioms merge
#print axioms positions
#print axioms forced
#print axioms mass_iff
end JointThird
