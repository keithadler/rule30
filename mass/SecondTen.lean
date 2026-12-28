import SecondBand
import WaveFrontier
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80
open Endpoint WaveReturn
open FiniteTransfer
namespace SecondTen
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 8192
theorem rewind {y t d q : Nat} (nz : y≠0) (late : 19017+206≤t+d)
    (width : q+1934=y.log2+t) (hi : d≤206)
    (w : Word) (len : w.length=d) :
    ∃ Y, trace Y d=w ∧ iter F d Y=iter F (t+d) y ∧
      Y >>> q=iter F t y >>> q := by
  let m := 206-d
  let a := t-m
  let r := y.log2+a-4219
  have pos : 19017≤a ∧ a+m=t ∧ m+d=206 := by unfold a m; omega
  have mem := SecondBand.ready.2 y nz a r pos.1 (by unfold r; omega)
  obtain ⟨p,_,law⟩ := List.any_eq_true.mp (List.all_eq_true.mp SecondBand.routes _ mem)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at law
  obtain ⟨x,tr,eq,ag⟩ := History.rewind p _ _ _ law.2 (List.replicate m false++w)
    (by rw [List.length_append,List.length_replicate,len,law.1];omega)
  rw [List.length_append,List.length_replicate,len,trace_add] at tr
  rw [List.length_append,List.length_replicate,len,← iter_F_add,
    show a+(m+d)=t+d by omega,iter_F_add] at eq
  have high : x >>> (r+2285)=iter F a y >>> (r+2285) := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight]
    exact ag _ (by omega)
  refine ⟨iter F m x,List.append_inj_right tr (by rw [trace_length,List.length_replicate]),eq,?_⟩
  rw [show q=r+2285+m by unfold r; omega,← pos.2.1,iter_F_add,iter_F_shiftRight,
      iter_F_shiftRight,high]

theorem recover {y t q b j : Nat} (nz : y ≠ 0) (late : 19025≤t)
    (width : q+1799=y.log2+t) (band : iter F t y >>> q=b) (tip : b∈tips)
    (small : j<5) (w : Word) (len : w.length=198+2*j) :
    ∃ Y, trace Y (198+2*j)=w ∧ iter F (198+2*j) Y=iter F (t+(198+2*j)) y ∧
      Locked q b Y := by
  let r := q-2420
  have a : r+2420=q := by unfold r; omega
  have m := SecondBand.ready.2 y nz t r (by omega) (by omega)
  have law := List.all_eq_true.mp SecondBand.tips_ok _ m
  simp only [Bool.or_eq_true,decide_eq_true_eq] at law
  have top : iter F t y >>> r >>> 2420=b := by rw [← Nat.shiftRight_add,a,band]
  have deep := law.resolve_left (fun ne => ne (top.symm ▸ tip))
  obtain ⟨Y,tr,e,g⟩ := rewind (t:=t) (d:=198+2*j) (q:=q-135) nz (by omega) (by omega) (by omega) w len
  refine ⟨Y,tr,e,?_,?_⟩
  · have eq := congrArg (fun n : Nat => n >>> 135) g
    simp only [← Nat.shiftRight_add,show q-135+135=q by omega,band] at eq
    exact eq
  · rw [g,show q-135=r+2285 by omega,Nat.shiftRight_add]
    exact deep

theorem common {y t q b : Nat} (live : Immortal y) (late : 19025≤t)
    (even : t%2=0) (width : q+1799=y.log2+t) (band : iter F t y >>> q=b) (tip : b∈tips) :
    ∃ d Z, 198≤d ∧ d≤206 ∧ d%2=0 ∧ Immortal Z ∧ Z=iter F (t+d) y ∧
      ∀ w : Word, w.length=d → ∃ Y, trace Y d=w ∧ iter F d Y=Z ∧ Locked q b Y := by
  obtain ⟨j,hj,z,_⟩ := survivesTo_exists_reset_in_five_even_steps y ((t+198)/2) 1
    (by omega) (live _)
  rw [show 2*((t+198)/2+j)=t+(198+2*j) by omega] at z
  exact ⟨198+2*j,_,by omega,by omega,by omega,(atReset live (t:=t+(198+2*j)) z).2,
    rfl,recover (nonzero live) late width band tip hj⟩

theorem simultaneous {y t q b : Nat} (live : Immortal y) (late : 19025≤t)
    (even : t%2=0) (width : q+1799=y.log2+t) (band : iter F t y >>> q=b) (tip : b∈tips) :
    ∃ d Z, 198≤d ∧ d≤206 ∧ Immortal Z ∧
      ∀ u : Word, Blocks u → u.length≤182 → u.length%2=0 →
        ∃ Y, Locked q b Y ∧ trace Y u.length=u ∧ iter F d Y=Z ∧ Immortal Y := by
  obtain ⟨d,Z,lo,hi,e,s,_,all⟩ := common live late even width band tip
  refine ⟨d,Z,lo,hi,s,?_⟩
  intro u hu a parity
  obtain ⟨v,hv,len,_⟩ := fill_even (n:=d-u.length) (by omega) (by omega)
  obtain ⟨Y,tr,m,l⟩ := all (u++v) (by rw [List.length_append,len];omega)
  have first := trace_take Y u.length d (by omega)
  rw [tr,List.take_append,Nat.sub_self,List.take_zero,List.append_nil,
    List.take_of_length_le (by omega : u.length≤u.length)] at first
  refine ⟨Y,l,first.symm,m,?_⟩
  intro H
  apply survivesTo_mono (show H≤d+(H+1) by omega)
  unfold SurvivesTo
  rw [trace_add,tr,m]
  exact (OddDescent.glue _ (Odd80.combine hu hv) _ (s _) (by simp [trace])).1
#print axioms simultaneous

def pairWord (apart : Bool) : Word :=
  sixes 26 ++ (block10 ++ (if apart then block6 ++ block10 else block10))

theorem both {y t q b : Nat} (live : Immortal y) (late : 19025≤t)
    (even : t%2=0) (width : q+1799=y.log2+t) (band : iter F t y >>> q=b) (tip : b∈tips) :
    ∃ d Z, 198≤d ∧ d≤206 ∧ Immortal Z ∧
      ∀ a : Bool, ∃ Y, Locked q b Y ∧ trace Y (pairWord a).length=pairWord a ∧
        iter F d Y=Z ∧ Immortal Y := by
  obtain ⟨d,Z,lo,hi,s,h⟩ := simultaneous live late even width band tip
  refine ⟨d,Z,lo,hi,s,fun a => h _ ?_ ?_ ?_⟩
  · apply Odd80.combine (blocks 26)
    cases a
    · exact .ten (.ten .empty)
    · exact .ten (.six (.ten .empty))
  · cases a <;> decide +kernel
  · cases a <;> decide +kernel

theorem position {a : Bool} {Y : Nat} (tr : trace Y (pairWord a).length=pairWord a) :
    (∀ i, i<162 → readBit Y i=Repeat84.clock i) ∧
    readBit Y 156=false ∧ MixedClock.gap Y 156=10 ∧ readBit Y 166=false ∧
    MixedClock.gap Y 166=(if a then 6 else 10) ∧
    (a=true → readBit Y 172=false ∧ MixedClock.gap Y 172=10) := by
  have get (i : Nat) (h : i<(pairWord a).length) : (pairWord a)[i]?=some (readBit Y i) := by
    conv => lhs; arg 1; rw [← tr]
    rw [List.getElem?_eq_getElem (by rw [trace_length];omega),trace_getElem _ _ _ h]
    rfl
  have len : 176≤(pairWord a).length := by cases a <;> decide +kernel
  have cert : (List.range 162).all (fun i => decide ((pairWord a)[i]?=some (Repeat84.clock i)))=true ∧
      (pairWord a)[156]?=some false ∧ (pairWord a)[162]?=some true ∧
      (pairWord a)[166]?=some false ∧ (pairWord a)[172]?=some (!a) ∧
      (a=true → (pairWord a)[178]?=some true) := by cases a <;> decide +kernel
  obtain ⟨all,c,d,e,f,g⟩ := cert
  rw [get _ (by omega),Option.some.injEq] at c d e f
  refine ⟨?_,c,by unfold MixedClock.gap; rw [show 156+6=162 by decide,d];rfl,e,?_,?_⟩
  · intro i h
    have j := of_decide_eq_true (List.all_eq_true.mp all i (List.mem_range.mpr h))
    rwa [get _ (by omega),Option.some.injEq] at j
  · unfold MixedClock.gap
    rw [show 166+6=172 by decide,f]
    cases a <;> rfl
  · intro h
    have last := g h
    rw [get _ (by rw [h];decide +kernel),Option.some.injEq] at last
    exact ⟨by rw [f,h];rfl,by unfold MixedClock.gap; rw [show 172+6=178 by decide,last];rfl⟩

theorem mass_iff : MassDiverges ↔ ∀ b∈tips, ∀ p, p<16 → ∀ M,
    ∃ q H, M≤q ∧ q%16=p ∧ ∃ a : Bool, ∀ Y, Locked q b Y →
      trace Y (pairWord a).length=pairWord a → ¬ SurvivesTo Y H := by
  constructor
  · intro md b _ p hp M
    let q := 16*M+p
    obtain ⟨H,ok⟩ := stabilize ((b+1)*2^q)
    refine ⟨q,H,by unfold q;omega,by unfold q;omega,false,?_⟩
    intro Y lock _ s
    have band := lock.1
    rw [Nat.shiftRight_eq_div_pow] at band
    have small : Y<(b+1)*2^q := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mp (by omega)
    obtain ⟨T,dead⟩ := finite_seeds_terminate_iff_mass_diverges.mpr md Y
    exact dead (ok Y small s T)
  intro tests
  apply finite_seeds_terminate_iff_mass_diverges.mp
  intro y
  apply Classical.byContradiction
  intro bad
  have live : Immortal y := fun H => Classical.byContradiction (fun e => bad ⟨H,e⟩)
  obtain ⟨s,b,lo,hi,even,tip,a⟩ := Endpoint.phase (nonzero live)
  obtain ⟨q,H,l,p,c,miss⟩ := tests b tip ((y.log2+s-1799)%16) (by omega) (y.log2+19025)
  let t := q+1799-y.log2
  have band : iter F t y >>> q=b := by
    have f := a t (by unfold t;omega) (by unfold t;omega)
    rwa [show y.log2+t-1799=q by unfold t;omega] at f
  obtain ⟨_,_,_,_,_,all⟩ := both live (by unfold t;omega) (by unfold t;omega)
      (by unfold t;omega) band tip
  obtain ⟨Y,lock,tr,_,sY⟩ := all c
  exact miss Y lock tr (sY H)
#print axioms both
#print axioms position
#print axioms mass_iff
end SecondTen
