import OrbitGate
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier Endpoint Adjacent Frame80 FixedFifth Repeat84
open FiniteTransfer
namespace Continuation
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

theorem unique {r b x y : Nat} (g : Gate r b x) (h : Gate r b y)
    (t : trace x (24+r)=trace y (24+r)) : x=y := by
  rw [trace_add,trace_add] at t
  have len : (trace x 24).length=(trace y 24).length := by simp [trace_length]
  have low := (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mp
    (List.append_inj_right t len)
  have high : iter F 24 x >>> r=iter F 24 y >>> r := Eq.trans g (Eq.symm h)
  apply (iter_F_and_trace_injective_on_seeds.2 24 _ _).mp
  refine ⟨?_,List.append_inj_left t len⟩
  exact (Repeat84.split (iter F 24 x) r).trans (by
    rw [low,high];exact (Repeat84.split (iter F 24 y) r).symm)

/-- The free suffix at time 24 and the observations before it can be selected independently. -/
theorem prescribe {r b Z : Nat} (wide : 264≤r) (tip : b∈tips)
    (head : Z >>> r=marker b) (v : List Bool) (len : v.length=24) :
    ∃ V, Gate r b V ∧ trace V 24=v ∧ iter F 24 V=Z := by
  have g : Z >>> (r-264+264)=iterR 264 (phaseHead b) := by rw [Nat.sub_add_cancel wide];exact head
  obtain ⟨x,tr,m,_⟩ := any_word (heads tip).1 g (List.replicate 240 false++v)
    (by rw [List.length_append,List.length_replicate,len])
  rw [show 264=240+24 by decide,trace_add] at tr
  rw [show 264=240+24 by decide,iter_F_add] at m
  exact ⟨iter F 240 x,by unfold Gate;rw [m,head],
    List.append_inj_right tr (by rw [trace_length,List.length_replicate]),m⟩

theorem bijection {r b : Nat} (wide : 264≤r) (tip : b∈tips)
    (w : List Bool) (len : w.length=24+r) :
    ∃ V, Gate r b V ∧ trace V (24+r)=w ∧
      ∀ Y, Gate r b Y → trace Y (24+r)=w → Y=V := by
  let a := w.take 24
  let z := w.drop 24
  have la : a.length=24 := by unfold a;rw [List.length_take];omega
  have lz : z.length=r := by unfold z;rw [List.length_drop];omega
  let Z := join r (seedOfTrace z%2^r) (marker b)
  have h : Z >>> r=marker b := Repeat84.drop _ _ _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  obtain ⟨V,g,t,m⟩ := prescribe wide tip h a la
  have endTrace : trace Z r=z := by
    have e := (seedOfTrace_spec z).2
    rw [lz] at e
    apply Eq.trans _ e
    apply (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mpr
    unfold Z; rw [Repeat84.crop,Nat.mod_mod]
  have tr : trace V (24+r)=w := by
    rw [trace_add,t,m,endTrace]
    exact List.take_append_drop _ _
  exact ⟨V,g,tr,fun Y h k => unique h g (k.trans tr.symm)⟩

theorem seventh_early {r b V : Nat} (wide : 363≤r) (tip : b∈tips) (g : Gate r b V)
    (live : SurvivesTo V (r+46)) : FirstTen.NextTen V (r+36) := by
  apply FixedFifth.locate (by exact live) (ResetCount.startZero (by omega : 0<r+46) live)
  have h : iter F 24 V >>> r∈FifthBand.band := by
    rw [show iter F 24 V >>> r=marker b from g];exact (heads tip).2.2.2.1
  obtain ⟨i,l,e⟩ := sixes h wide
  refine ⟨24+i,by omega,?_⟩
  intro same
  apply e
  rw [same]
  unfold clock MixedClock.cycle
  congr 1
  exact propext (by omega)

/-- A single marker equality is enough to run the exclusion test. -/
def Stops (r b H : Nat) := ∀ V, Gate r b V → ¬SurvivesTo V H

theorem mass_iff : MassDiverges ↔ ∀ b∈tips, ∀ p, p<16 → ∀ M,
    ∃ r H, M≤r ∧ r%16=p ∧ Stops r b H := by
  constructor
  · intro md b tip p hp M
    let r := 16*(M+264)+p
    obtain ⟨H,ok⟩ := stabilize ((b+1)*2^(r+2661+375))
    refine ⟨r,H,by unfold r;omega,by unfold r;omega,?_⟩
    intro V g live
    have top := FixedFifth.head tip (automatic (by unfold r;omega) tip g).2.1
    rw [Nat.shiftRight_eq_div_pow] at top
    have small : V<(b+1)*2^(r+2661+375) :=
      (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mp (by rw [top];omega)
    obtain ⟨T,dead⟩ := finite_seeds_terminate_iff_mass_diverges.mpr md V
    exact dead (ok V small live T)
  intro tests
  apply finite_seeds_terminate_iff_mass_diverges.mp
  intro x
  apply Classical.byContradiction
  intro bad
  have live : Immortal x := fun H => Classical.byContradiction (fun e => bad ⟨H,e⟩)
  obtain ⟨s,b,lo,hi,even,tip,a⟩ := Endpoint.phase (nonzero live)
  let p := (x.log2+s-4595)%16
  have hp : p<16 := by unfold p;omega
  obtain ⟨r,H,l,hp',test⟩ := tests b tip p hp (x.log2+s+22002)
  let t := r+4595-x.log2
  have band : iter F t x >>> (r+2661+135)=b := by
    have e := a t (by unfold t;omega) (by unfold t; unfold p at hp';omega)
    rwa [show x.log2+t-1799=r+2661+135 by unfold t;omega] at e
  obtain ⟨V,iz,m,_⟩ := orbit_full live (by unfold t;omega) (by unfold t; unfold p at hp';omega)
    (by unfold t;omega) band tip
  have g := reaches (nonzero live) (by unfold t;omega) (by unfold t;omega) band tip m
  rw [Nat.add_sub_cancel] at g
  exact test V g (iz H)
#print axioms bijection
#print axioms seventh_early
#print axioms mass_iff
end Continuation
