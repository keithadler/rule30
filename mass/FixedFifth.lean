import FifthBand
import FifthGap
import WaveEndpoint
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80
open Endpoint WaveReturn
namespace FixedFifth
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 8192
theorem rewind {y t d q : Nat} (nz : y≠0) (late : 21994+264≤t+d)
    (width : q+1934=y.log2+t) (hi : d≤264)
    (w : Word) (len : w.length=d) :
    ∃ Y, trace Y d=w ∧ iter F d Y=iter F (t+d) y ∧
      Y >>> q=iter F t y >>> q := by
  let m := 264-d
  let a := t-m
  let r := y.log2+a-4859
  have pos : 21994≤a ∧ a+m=t ∧ m+d=264 := by unfold a m; omega
  have mem := FifthBand.ready.2 y nz a r pos.1 (by unfold r; omega)
  obtain ⟨p,_,law⟩ := List.any_eq_true.mp (List.all_eq_true.mp FifthBand.routes _ mem)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at law
  obtain ⟨x,tr,eq,ag⟩ := History.rewind p _ _ _ law.2 (List.replicate m false++w)
    (by rw [List.length_append,List.length_replicate,len,law.1];omega)
  rw [List.length_append,List.length_replicate,len,trace_add] at tr
  rw [List.length_append,List.length_replicate,len,← iter_F_add,
    show a+(m+d)=t+d by omega,iter_F_add] at eq
  have high : x >>> (r+2925)=iter F a y >>> (r+2925) := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight]
    exact ag _ (by omega)
  refine ⟨iter F m x,List.append_inj_right tr (by rw [trace_length,List.length_replicate]),eq,?_⟩
  rw [show q=r+2925+m by unfold r; omega,← pos.2.1,iter_F_add,iter_F_shiftRight,
      iter_F_shiftRight,high]

theorem recover {y t q b j : Nat} (nz : y ≠ 0) (late : 22002≤t)
    (width : q+1799=y.log2+t) (band : iter F t y >>> q=b) (tip : b∈tips)
    (small : j<5) (w : Word) (len : w.length=256+2*j) :
    ∃ Y, trace Y (256+2*j)=w ∧ iter F (256+2*j) Y=iter F (t+(256+2*j)) y ∧
      Locked q b Y := by
  let r := q-3060
  have a : r+3060=q := by unfold r; omega
  have m := FifthBand.ready.2 y nz t r (by omega) (by omega)
  have law := List.all_eq_true.mp FifthBand.tips_ok _ m
  simp only [Bool.or_eq_true,decide_eq_true_eq] at law
  have top : iter F t y >>> r >>> 3060=b := by rw [← Nat.shiftRight_add,a,band]
  have deep := law.resolve_left (fun ne => ne (top.symm ▸ tip))
  obtain ⟨Y,tr,e,g⟩ := rewind (t:=t) (d:=256+2*j) (q:=q-135) nz (by omega) (by omega) (by omega) w len
  refine ⟨Y,tr,e,?_,?_⟩
  · have eq := congrArg (fun n : Nat => n >>> 135) g
    simp only [← Nat.shiftRight_add,show q-135+135=q by omega,band] at eq
    exact eq
  · rw [g,show q-135=r+2925 by omega,Nat.shiftRight_add]
    exact deep

theorem common {y t q b : Nat} (live : Immortal y) (late : 22002≤t)
    (even : t%2=0) (width : q+1799=y.log2+t) (band : iter F t y >>> q=b) (tip : b∈tips) :
    ∃ d Z, 256≤d ∧ d≤264 ∧ d%2=0 ∧ Immortal Z ∧ Z=iter F (t+d) y ∧
      ∀ w : Word, w.length=d → ∃ Y, trace Y d=w ∧ iter F d Y=Z ∧ Locked q b Y := by
  obtain ⟨j,hj,z,_⟩ := survivesTo_exists_reset_in_five_even_steps y ((t+256)/2) 1
    (by omega) (live _)
  rw [show 2*((t+256)/2+j)=t+(256+2*j) by omega] at z
  exact ⟨256+2*j,_,by omega,by omega,by omega,(atReset live (t:=t+(256+2*j)) z).2,
    rfl,recover (nonzero live) late width band tip hj⟩

def Full (q b Z : Nat) := ∀ u : Word, Blocks u → u.length=240 →
  ∃ y, Locked (q+135) b y ∧ trace y 240=u ∧ iter F 240 y=Z

theorem orbit_full {y t q b : Nat} (live : Immortal y) (late : 22002≤t)
    (even : t%2=0) (width : q+135+1799=y.log2+t)
    (band : iter F t y >>> (q+135)=b) (tip : b∈tips) :
    ∃ Z, Immortal Z ∧ iter F 24 Z=iter F (t+264) y ∧ Full q b Z := by
  obtain ⟨d,U,lo,hi,e,s,orbit,all⟩ := common live late even width band tip
  obtain ⟨v,hv,len,_⟩ := fill_even (n:=d-240) (by omega) (by omega)
  have lift (u : Word) (l : u.length=240) :
      ∃ Y, Locked (q+135) b Y ∧ trace Y 240=u ∧
        iter F (d-240) (iter F 240 Y)=U ∧ trace (iter F 240 Y) (d-240)=v := by
    obtain ⟨Y,tr,m,h⟩ := all (u++v) (by rw [List.length_append,len,l];omega)
    have g := congrArg (List.take 240) tr
    rw [trace_take _ _ _ (by omega),List.take_append,l,Nat.sub_self,List.take_zero,List.append_nil,
      List.take_of_length_le (by omega : u.length≤240)] at g
    have eq : 240+(d-240)=d := by omega
    refine ⟨Y,h,g,by rw [← iter_F_add,eq,m],?_⟩
    apply List.append_cancel_left (as:=u)
    conv => lhs; lhs; rw [← g]
    rw [← trace_add,eq,tr]
  obtain ⟨X,_,_,meet,hist⟩ := lift (sixes 40) (by decide +kernel : (sixes 40).length=240)
  let Z := iter F 240 X
  refine ⟨Z,?_,?_,?_⟩
  · intro H
    apply survivesTo_mono (show H≤d-240+(H+1) by omega)
    unfold SurvivesTo Z
    rw [trace_add,hist,meet]
    exact (OddDescent.glue _ hv _ (s _) (by simp [trace])).1
  · rw [show 24=(d-240)+(264-d) by omega,iter_F_add]
    unfold Z
    rw [meet,orbit,← iter_F_add,show t+d+(264-d)=t+264 by omega]
  intro u _ l
  obtain ⟨Y,h,tr,m,k⟩ := lift u l
  exact ⟨Y,h,tr,(iter_F_and_trace_injective_on_seeds.2 (d-240) _ _).mp
    ⟨m.trans meet.symm,k.trans hist.symm⟩⟩

theorem full {y t q b : Nat} (live : Immortal y) (late : 22002≤t)
    (even : t%2=0) (width : q+135+1799=y.log2+t)
    (band : iter F t y >>> (q+135)=b) (tip : b∈tips) :
    ∃ Z, Immortal Z ∧ Full q b Z := by
  obtain ⟨Z,s,_,f⟩ := orbit_full live late even width band tip
  exact ⟨Z,s,f⟩

open SixMerge Repeat84

/-- All three orderings of two sixes and one ten after the fifth ten. -/
def suffix (i : Fin 3) : Word :=
  block10 ++ (if i=0 then block10 ++ (block6 ++ block6)
              else if i=1 then block6 ++ (block10 ++ block6)
              else block6 ++ (block6 ++ block10))

theorem valid (i : Fin 3) : Blocks (suffix i) ∧ (suffix i).length=32 := by
  unfold suffix
  split
  · exact ⟨.ten (.ten (.six (.six .empty))),rfl⟩
  split
  · exact ⟨.ten (.six (.ten (.six .empty))),rfl⟩
  · exact ⟨.ten (.six (.six (.ten .empty))),rfl⟩

def Fan (q b V : Nat) := ∀ i : Fin 3, ∃ U,
  Six q b U ∧ trace U 32=suffix i ∧ iter F 32 U=V

theorem fan {q b V : Nat} (f : Full q b V) : Fan q b V := by
  intro i
  have lift (a j) : ∃ y, Locked (q+135) b y ∧ trace y 208=word a j ∧
      iter F 32 (iter F 208 y)=V ∧ trace (iter F 208 y) 32=suffix i := by
    obtain ⟨Y,h,tr,m⟩ := f _ (Odd80.combine (legal a j).1 (valid i).1)
      (by rw [List.length_append,(legal a j).2,(valid i).2])
    rw [show 240=208+32 by decide,trace_add] at tr
    exact ⟨Y,h,List.append_inj_left tr (by rw [trace_length,(legal a j).2]),
      by rw [← iter_F_add];exact m,List.append_inj_right tr (by rw [trace_length,(legal a j).2])⟩
  obtain ⟨X,_,_,meet,hist⟩ := lift false 0
  refine ⟨iter F 208 X,?_,hist,meet⟩
  intro a j
  obtain ⟨Y,h,tr,m,k⟩ := lift a j
  exact ⟨Y,h,tr,(iter_F_and_trace_injective_on_seeds.2 32 _ _).mp
    ⟨m.trans meet.symm,k.trans hist.symm⟩⟩

theorem positions {i : Fin 3} {U : Nat} (tr : trace U 32=suffix i) :
    FirstTen.NextTen U 7 ∧ readBit U 0=false ∧ MixedClock.gap U 0=10 ∧
    readBit U 10=false ∧ MixedClock.gap U 10=(if i=0 then 10 else 6) ∧
    readBit U (10+6*i.val)=false ∧ MixedClock.gap U (10+6*i.val)=10 := by
  have cert : ∀ k : Fin 3,
      (List.range 6).all (fun j => decide ((suffix k)[j]?=some (clock j)))=true ∧
      (suffix k)[0]?=some false ∧ (suffix k)[6]?=some true ∧
      (suffix k)[10]?=some false ∧ (suffix k)[16]?=some (decide (k=0)) ∧
      (suffix k)[10+6*k.val]?=some false ∧ (suffix k)[10+6*k.val+6]?=some true := by
    decide +kernel
  have get (j : Nat) (h : j<32) : (suffix i)[j]?=some (readBit U j) := by
    rw [← tr,List.getElem?_eq_getElem (by rw [trace_length];omega),trace_getElem _ _ _ h]
    rfl
  obtain ⟨all,a,b,c,d,e,f⟩ := cert i
  rw [get _ (by omega),Option.some.injEq] at a b c d e f
  have ten : MixedClock.gap U 0=10 := by unfold MixedClock.gap; rw [show 0+6=6 by decide,b];rfl
  refine ⟨⟨0,by decide,a,ten,?_⟩,a,ten,c,?_,e,by unfold MixedClock.gap; rw [f];rfl⟩
  · intro j h
    have g := of_decide_eq_true (List.all_eq_true.mp all j (List.mem_range.mpr h))
    rwa [get _ (by omega),Option.some.injEq] at g
  unfold MixedClock.gap
  rw [show 10+6=16 by decide,d]
  by_cases h : i=0 <;> simp [h]

theorem head {q b V : Nat} (tip : b∈tips) (f : Fan q b V) :
    V >>> (q+375)=b := by
  obtain ⟨U,s,_,e⟩ := f 0
  rw [← e,show q+375=q+208+135+16*2 by omega,iter_F_shiftRight,(returns_head s tip).1]
  exact Endpoint.cycle tip 2

theorem deadline {q b V : Nat} (tip : b∈tips) (f : Fan q b V)
    (same : ∀ i, i<q+375 → readBit V i=clock i) : ¬SurvivesTo V (q+395) :=
  WaveReturn.deadline (q:=q+375) (by omega) (by rw [head tip f];exact tip) same

/- Finite form of FirstTen.second. Only ten observations beyond c are needed. -/
open MixedClock in
theorem locate {y c : Nat} (live : SurvivesTo y (c+10)) (zero : readBit y 0=false)
    (miss : ∃ i, i<c ∧ readBit y i≠clock i) : FirstTen.NextTen y c := by
  obtain ⟨i,lt,bad⟩ := miss
  let P (t : Nat) := readBit y t ≠ clock t
  have least (n : Nat) (hn : P n) : ∃ t, t≤n ∧ P t ∧ ∀ u, u<t → ¬P u := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases e : ∃ u, u<n ∧ P u
      · obtain ⟨u,ltu,p⟩ := e
        obtain ⟨t,l,b,hb⟩ := ih u ltu p
        exact ⟨t,by omega,b,hb⟩
      exact ⟨n,Nat.le_refl _,hn,fun u l p => e ⟨u,l,p⟩⟩
  obtain ⟨t,bound,b,prior⟩ := least i bad
  unfold P at b
  have before (u : Nat) (l : u<t) : readBit y u=clock u :=
    Classical.byContradiction (prior u l)
  have pos : 0<t := by
    apply Classical.byContradiction
    intro h
    have et : t=0 := by omega
    rw [et,zero] at b
    exact b rfl
  let a := (t-1)/6*6
  have z := before a (by unfold a; omega)
  rw [show clock a=false by simp [clock,a]] at z
  have l : SurvivesTo y (a+11) := survivesTo_mono (by unfold a;omega) live
  have e := gap_spec l z (t-a) (by unfold gap a; split <;> omega)
  rw [show a+(t-a)=t by unfold a; omega] at e
  rw [e] at b
  have g : gap y a=6 ∨ gap y a=10 := by unfold gap; split <;> simp
  unfold clock at b
  have mismatch : ¬ (0<t-a ∧ t-a<gap y a ↔ t%6 ≠ 0) := fun e => b (by simp only [e])
  refine ⟨a,?_,z,?_,fun u hu => before u (by unfold a at *; omega)⟩ <;>
    unfold a at * <;> omega

theorem shifted {q b V : Nat} (tip : b∈tips) (f : Full q b V) :
    Six (q+32) b V := by
  intro a i
  obtain ⟨x,h,tr,e⟩ := f _ (Odd80.combine (valid 0).1 (SixMerge.legal a i).1)
    (by rw [List.length_append,(valid 0).2,(SixMerge.legal a i).2])
  have deep := h.2
  rw [Nat.add_sub_cancel] at deep
  have period : deepTips.all (fun c => decide (iterR 32 c=c))=true := by decide +kernel
  have p := of_decide_eq_true (List.all_eq_true.mp period _ deep)
  rw [show 240=32+208 by decide,trace_add] at tr
  refine ⟨iter F 32 x,⟨?_,?_⟩,List.append_inj_right tr (by rw [trace_length,(valid 0).2]),
    by rw [← iter_F_add];exact e⟩
  · rw [show q+32+135=q+135+32 by omega,iter_F_shiftRight,h.1]
    exact Endpoint.cycle tip 2
  rw [Nat.add_sub_cancel,iter_F_shiftRight,p]
  exact deep


theorem need {V c : Nat} (live : SurvivesTo V (c+85))
    (dead : (∀ i, i<c → readBit V i=clock i) → ¬SurvivesTo V (c+85)) :
    FirstTen.NextTen V c := by
  refine locate (y:=V) (c:=c) (survivesTo_mono (by omega) live)
    (startZero (by omega : 0<c+85) live) ?_
  apply Classical.byContradiction
  intro no
  exact dead (fun i l => Classical.byContradiction (fun e => no ⟨i,l,e⟩)) live
/-- The deadline acts on a finite common continuation, with no infinite-seed hypothesis. -/
theorem seventh {m q b V : Nat} (lo : start m≤q+240) (hi : q+240≤start m+71)
    (tip : b∈tips) (s : Six (q+32) b V) (live : SurvivesTo V (start m+85)) :
    FirstTen.NextTen V (start m) := by
  exact need live (after_four (q:=q+32) (m:=m) lo hi tip s)

/-- We count from the endpoint V at 240. The shorter six-history test counts
from U at 208, so the same V can be viewed at the aligned width q+32. -/
def Test (p m b H : Nat) := ∀ V, Fan (target p m-32) b V →
    Six (target p m) b V → FirstTen.NextTen V (start (m+1)) → ¬SurvivesTo V H

theorem mass_iff : MassDiverges ↔ ∀ b∈tips, ∀ p, p<16 → ∀ M,
    ∃ m H, M≤m ∧ Test p m b H := by
  constructor
  · intro md b tip p hp M
    obtain ⟨m,H,l,test⟩ := fifth_iff.mp md b tip p hp M
    exact ⟨m,H,l,fun V _ s => test V s⟩
  intro tests
  apply finite_seeds_terminate_iff_mass_diverges.mp
  intro x
  apply Classical.byContradiction
  intro bad
  have live : Immortal x := fun H => Classical.byContradiction (fun e => bad ⟨H,e⟩)
  obtain ⟨s,b,lo,hi,even,tip,a⟩ := Endpoint.phase (nonzero live)
  let p := (x.log2+s-1799+9)%16
  have hp : p<16 := by unfold p;omega
  obtain ⟨m,H,l,test⟩ := tests b tip p hp (x.log2+s+22034)
  let q := target p m-32
  have lim := target_spec p m hp
  have size : x.log2+s+22002≤q ∧ q%16=(x.log2+s-1799+9)%16 := by
    unfold q; omega
  let t := q+135+1799-x.log2
  have band : iter F t x >>> (q+135)=b := by
    have g := a t (by unfold t;omega) (by unfold t;omega)
    rwa [show x.log2+t-1799=q+135 by unfold t;omega] at g
  obtain ⟨V,iz,f⟩ := full live (by unfold t;omega) (by unfold t;omega)
    (by unfold t;omega) band tip
  have sx := shifted tip f
  have gap := seventh (m:=m+1) (q:=q) (by unfold q;omega) (by unfold q;omega) tip sx (iz _)
  rw [show q+32=target p m by unfold q;omega] at sx
  exact test V (fan f) sx gap (iz H)
#print axioms positions
#print axioms fan
#print axioms full
#print axioms shifted
#print axioms deadline
#print axioms seventh
#print axioms mass_iff
end FixedFifth
