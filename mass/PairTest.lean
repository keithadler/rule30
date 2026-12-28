import PairRoutes
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80
namespace Endpoint
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def Locked (q b Y : Nat) := Y >>> q=b ∧ Y >>> (q-135) ∈ deepTips

theorem recover {y t q b j : Nat} (nz : y ≠ 0) (late : 17100≤t)
    (width : q+1799=y.log2+t) (band : iter F t y >>> q=b) (tip : b∈tips)
    (small : j<5) (w : Word) (len : w.length=174+2*j) :
    ∃ Y, trace Y (174+2*j)=w ∧ iter F (174+2*j) Y=iter F (t+(174+2*j)) y ∧
      Locked q b Y := by
  let r := q-2000
  have a : r+2000=q := by unfold r; omega
  have m := EndpointBand.ready.2 y nz t r (by omega) (by omega)
  have law := List.all_eq_true.mp pairRoutes _ m
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at law
  have top : iter F t y >>> r >>> 2000=b := by rw [← Nat.shiftRight_add,a,band]
  obtain ⟨deep,good⟩ := law.resolve_left (fun ne => ne (top.symm ▸ tip))
  obtain ⟨p,_,hp⟩ := List.any_eq_true.mp (List.all_eq_true.mp good j (List.mem_range.mpr small))
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hp
  obtain ⟨Y,tr,e,g⟩ := History.rewind p _ _ _ hp.2 w (len.trans hp.1.symm)
  rw [len] at tr e
  have eq (n : Nat) (l : r+1865≤n) : Y >>> n=iter F t y >>> n := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight]
    exact g _ (by omega)
  refine ⟨Y,tr,by rw [e,← iter_F_add],(eq _ (by omega)).trans band,?_⟩
  rw [eq _ (by omega),show q-135=r+1865 by omega,Nat.shiftRight_add]
  exact deep

theorem common {y t q b : Nat} (live : Immortal y) (late : 17100≤t)
    (even : t%2=0) (width : q+1799=y.log2+t) (band : iter F t y >>> q=b) (tip : b∈tips) :
    ∃ d Z, 174≤d ∧ d≤182 ∧ d%2=0 ∧ Immortal Z ∧ Z=iter F (t+d) y ∧
      ∀ w : Word, w.length=d → ∃ Y, trace Y d=w ∧ iter F d Y=Z ∧ Locked q b Y := by
  obtain ⟨j,hj,z,_⟩ := survivesTo_exists_reset_in_five_even_steps y ((t+174)/2) 1
    (by omega) (live _)
  rw [show 2*((t+174)/2+j)=t+(174+2*j) by omega] at z
  exact ⟨174+2*j,_,by omega,by omega,by omega,(atReset live (t:=t+(174+2*j)) z).2,
    rfl,recover (nonzero live) late width band tip hj⟩

theorem double {y t q b : Nat} (live : Immortal y) (late : 17100≤t)
    (even : t%2=0) (width : q+1799=y.log2+t) (band : iter F t y >>> q=b) (tip : b∈tips)
    {v : Word} (mem : v ∈ words 158) :
    ∃ Y, Locked q b Y ∧ trace Y 158=v ∧ Immortal Y ∧
      ∃ h∈reps, ∀ w∈words 158, ∃ x, Permanent (q+1641) h 158 Y x ∧ trace x 158=w := by
  obtain ⟨d,Z,lo,hi,e,s,_,all⟩ := common live late even width band tip
  obtain ⟨u,a,l,_⟩ := fill_even (n:=d-158) (by omega) (by omega)
  obtain ⟨bv,lv⟩ := sound mem
  have len : (v++u).length=d := by rw [List.length_append,lv,l]; omega
  obtain ⟨Y,tr,m,locked⟩ := all _ len
  have glue {z x n : Nat} {p : Word} (b : Blocks p) (t : trace x n=p)
      (e : iter F n x=z) (live : Immortal z) : Immortal x := by
    intro H
    apply survivesTo_mono (show H≤n+(H+1) by omega)
    unfold SurvivesTo
    rw [trace_add,t,e]
    exact (OddDescent.glue _ b _ (live _) (by simp [trace])).1
  have sy := glue (Odd80.combine bv a) tr m s
  have first := trace_take Y 158 d (by omega)
  rw [tr,List.take_append,lv,Nat.sub_self,List.take_zero,List.append_nil,
    List.take_of_length_le (by omega : v.length≤158)] at first
  obtain ⟨h,head,lifted⟩ := lift (by omega) tip locked.1
  refine ⟨Y,locked,first.symm,sy,h,head,?_⟩
  intro w hw
  obtain ⟨b,lw⟩ := sound hw
  obtain ⟨x,⟨i,k,e,_⟩,f⟩ := realized (by omega) head lifted (by decide : 1≤1) (sy _) w b lw
  exact ⟨x,⟨i,k,e,glue b f e sy⟩,f⟩
end Endpoint

namespace Endpoint

/-- The first word leads to Y. The second begins there.
The chosen pair may depend on the width. -/
def MissingPair (q b H : Nat) (w v : Word) :=
  ∀ Y, Locked q b Y → trace Y 158=v → ∀ h∈reps, ∀ x,
    Row (q+1641) h 158 Y H x → trace x 158≠w

theorem pair_iff : MassDiverges ↔ ∀ b∈tips, ∀ p, p<16 → ∀ M,
    ∃ q H, M≤q ∧ 293≤q ∧ q%16=p ∧ 11≤H ∧
      ∃ w∈words 158, ∃ v∈words 158, MissingPair q b H w v := by
  constructor
  · intro md b tip p hp M
    let q := 16*M+304+p
    obtain ⟨H,ok⟩ := FiniteTransfer.stabilize (2^(q+1642))
    have pos : 0<(words 158).length := Nat.lt_of_lt_of_le (by decide : 0<154603)
      (minimum (D:=158) (by decide) (by decide) (by decide)).1
    have mem := List.get_mem (words 158) ⟨0,pos⟩
    refine ⟨q,H+11,by unfold q;omega,by unfold q;omega,by unfold q;omega,by omega,_,mem,_,mem,?_⟩
    rintro Y _ _ h _ x ⟨i,_,_,s⟩ _
    obtain ⟨T,dead⟩ := finite_seeds_terminate_iff_mass_diverges.mpr md x
    have small : x<2^(q+1642) := by
      rw [show q+1642=x.log2+1 by omega]
      exact Nat.lt_log2_self
    exact dead (ok x small (survivesTo_mono (by omega) s) T)
  intro tests
  apply finite_seeds_terminate_iff_mass_diverges.mp
  intro y
  apply Classical.byContradiction
  intro bad
  have live : Immortal y := fun H => Classical.byContradiction (fun e => bad ⟨H,e⟩)
  obtain ⟨s,b,lo,hi,even,tip,a⟩ := phase (nonzero live)
  obtain ⟨q,H,l,wide,p,time,w,mw,v,mv,miss⟩ :=
    tests b tip ((y.log2+s-1799)%16) (by omega) (y.log2+s)
  let t := q+1799-y.log2
  have band : iter F t y >>> q=b := by
    have f := a t (by unfold t;omega) (by unfold t;omega)
    rwa [show y.log2+t-1799=q by unfold t;omega] at f
  obtain ⟨Y,k,r,_,h,head,all⟩ := double live (by unfold t;omega) (by unfold t;omega)
    (by unfold t;omega) band tip mv
  obtain ⟨x,⟨i,u,m,surv⟩,tr⟩ := all w mw
  exact miss Y k r h head x ⟨i,u,m,surv _⟩ tr
#print axioms double
#print axioms pair_iff
end Endpoint
