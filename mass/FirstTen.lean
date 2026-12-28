import FirstTenBand
import WaveFrontier
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80
open Endpoint WaveReturn
namespace FirstTen
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def introWord := sixes 26 ++ block10

theorem recover {y t q b j : Nat} (nz : y ≠ 0) (late : 18000≤t)
    (width : q+1799=y.log2+t) (band : iter F t y >>> q=b) (tip : b∈tips)
    (small : j<5) (w : Word) (len : w.length=182+2*j) :
    ∃ Y, trace Y (182+2*j)=w ∧ iter F (182+2*j) Y=iter F (t+(182+2*j)) y ∧
      Locked q b Y := by
  let r := q-2100
  have a : r+2100=q := by unfold r; omega
  have m := FirstTenBand.ready.2 y nz t r (by omega) (by omega)
  have law := List.all_eq_true.mp FirstTenBand.routes _ m
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at law
  have top : iter F t y >>> r >>> 2100=b := by rw [← Nat.shiftRight_add,a,band]
  obtain ⟨deep,good⟩ := law.resolve_left (fun ne => ne (top.symm ▸ tip))
  obtain ⟨p,_,hp⟩ := List.any_eq_true.mp (List.all_eq_true.mp good j (List.mem_range.mpr small))
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hp
  obtain ⟨Y,tr,e,g⟩ := History.rewind p _ _ _ hp.2 w (len.trans hp.1.symm)
  rw [len] at tr e
  have eq (n : Nat) (l : r+1965≤n) : Y >>> n=iter F t y >>> n := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight]
    exact g _ (by omega)
  refine ⟨Y,tr,by rw [e,← iter_F_add],(eq _ (by omega)).trans band,?_⟩
  rw [eq _ (by omega),show q-135=r+1965 by omega,Nat.shiftRight_add]
  exact deep

theorem common {y t q b : Nat} (live : Immortal y) (late : 18000≤t)
    (even : t%2=0) (width : q+1799=y.log2+t) (band : iter F t y >>> q=b) (tip : b∈tips) :
    ∃ d Z, 182≤d ∧ d≤190 ∧ d%2=0 ∧ Immortal Z ∧ Z=iter F (t+d) y ∧
      ∀ w : Word, w.length=d → ∃ Y, trace Y d=w ∧ iter F d Y=Z ∧ Locked q b Y := by
  obtain ⟨j,hj,z,_⟩ := survivesTo_exists_reset_in_five_even_steps y ((t+182)/2) 1
    (by omega) (live _)
  rw [show 2*((t+182)/2+j)=t+(182+2*j) by omega] at z
  exact ⟨182+2*j,_,by omega,by omega,by omega,(atReset live (t:=t+(182+2*j)) z).2,
    rfl,recover (nonzero live) late width band tip hj⟩

theorem fixed {y t q b : Nat} (live : Immortal y) (late : 18000≤t)
    (even : t%2=0) (width : q+1799=y.log2+t) (band : iter F t y >>> q=b) (tip : b∈tips) :
    ∃ Y, Locked q b Y ∧ trace Y 166=introWord ∧ Immortal Y := by
  obtain ⟨d,Z,lo,hi,e,s,_,all⟩ := common live late even width band tip
  obtain ⟨v,hv,len,_⟩ := fill_even (n:=d-166) (by omega) (by omega)
  have a : introWord.length=166 := by rfl
  obtain ⟨Y,tr,m,l⟩ := all (introWord++v) (by rw [List.length_append,a,len];omega)
  have first := trace_take Y 166 d (by omega)
  rw [tr,List.take_append,a,Nat.sub_self,List.take_zero,List.append_nil,
    List.take_of_length_le (by omega : introWord.length≤166)] at first
  refine ⟨Y,l,first.symm,?_⟩
  intro H
  apply survivesTo_mono (show H≤d+(H+1) by omega)
  unfold SurvivesTo
  rw [trace_add,tr,m]
  exact (OddDescent.glue _ (Odd80.combine (Odd80.combine (blocks 26) (.ten .empty)) hv)
    _ (s _) (by simp [trace])).1

theorem position {Y : Nat} (tr : trace Y 166=introWord) :
    (∀ i, i<162 → readBit Y i=Repeat84.clock i) ∧
    readBit Y 156=false ∧ MixedClock.gap Y 156=10 := by
  have cert : (List.range 162).all (fun i => decide (introWord[i]?=some (Repeat84.clock i)))=true ∧
      introWord[156]?=some false ∧ introWord[162]?=some true := by decide +kernel
  have get (i : Nat) (h : i<166) : introWord[i]?=some (readBit Y i) := by
    rw [← tr,List.getElem?_eq_getElem (by rw [trace_length];omega),trace_getElem _ _ _ h]
    rfl
  obtain ⟨all,a,c⟩ := cert
  rw [get _ (by decide),Option.some.injEq] at a c
  refine ⟨?_,a,by unfold MixedClock.gap; rw [show 156+6=162 by decide,c];rfl⟩
  intro i h
  have j := of_decide_eq_true (List.all_eq_true.mp all i (List.mem_range.mpr h))
  rwa [get _ (by omega),Option.some.injEq] at j
#print axioms fixed
#print axioms position
end FirstTen
