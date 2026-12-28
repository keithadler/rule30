import WaveMixed
import PairTest
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Endpoint Repeat84 Frame80 Adjacent FiniteTransfer MixedClock
namespace WaveReturn
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def sixes : Nat → List Bool
  | 0 => []
  | n+1 => block6++sixes n

theorem blocks (n : Nat) : Blocks (sixes n) := by
  induction n with
  | zero => exact .empty
  | succ n ih => exact .six ih

theorem begin_run {q b x t H : Nat} (live : Immortal x) (late : 17100≤t)
    (even : t%2=0) (sz : q+1799=x.log2+t) (band : iter F t x >>> q=b)
    (tip : b∈tips) :
    ∃ y, Locked q b y ∧ SurvivesTo y H ∧ ∀ i, i<162 → readBit y i=clock i := by
  obtain ⟨d,Z,lo,hi,e,s,_,mid⟩ := Endpoint.common live late even sz band tip
  obtain ⟨u,hu,len,take⟩ := fill_even (n:=d-156) (by omega) (by omega)
  have l : (sixes 26).length=156 := by rfl
  obtain ⟨y,tr,m,locked⟩ := mid (sixes 26++u) (by rw [List.length_append,l,len];omega)
  have ok : SurvivesTo y (d+(H+1)) := by
    unfold SurvivesTo
    rw [trace_add,tr,m]
    exact (OddDescent.glue _ (Odd80.combine (blocks 26) hu) _ (s (H+1))
      (by intro a; have := trace_length Z (H+1);rw [a,List.length_nil] at this;omega)).1
  refine ⟨y,locked,survivesTo_mono (by omega) ok,?_⟩
  have a : trace y 162=(List.range 162).map clock := by
    rw [← trace_take y 162 d (by omega),tr,List.take_append,l,
        List.take_of_length_le (by omega : (sixes 26).length≤162),
        show 162-156=6 by decide,take]
    decide +kernel
  intro i lt
  have k := congrArg (fun w : List Bool => w[i]?) a
  rwa [List.getElem?_eq_getElem (by rw [trace_length];omega),
      List.getElem?_eq_getElem (by simp [lt]),List.getElem_map,List.getElem_range,
      trace_getElem _ _ _ lt,Option.some.injEq] at k

def width (p m : Nat) := start (m+1)+56+(p+4)%16

theorem limits (p m : Nat) (hp : p<16) :
    m≤width p m ∧ 158≤width p m ∧ width p m%16=p ∧
    start (m+1)+56≤width p m ∧ width p m≤start (m+1)+71 := by
  unfold width start
  simp only [show (2:Nat)^85=38685626227668133590597632 by decide]; omega

theorem firstTen {y q H : Nat} (live : SurvivesTo y (H+q+29))
    (pre : ∀ i, i<162 → readBit y i=clock i)
    (miss : ∃ i, i<q-56 ∧ readBit y i≠clock i) :
    ∃ j, 156≤j ∧ j+6<q-56 ∧ readBit y j=false ∧ gap y j=10 ∧
      ∀ i, i<j+6 → readBit y i=clock i := by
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
  have pos : 162≤t := Nat.le_of_not_gt (fun l => b (pre t l))
  let a := (t-1)/6*6
  have z := before a (by unfold a; omega)
  rw [show clock a=false by simp [clock,a]] at z
  have l : SurvivesTo y (a+11) := survivesTo_mono (by unfold a; omega) live
  have e := gap_spec l z (t-a) (by unfold gap a; split <;> omega)
  rw [show a+(t-a)=t by unfold a; omega] at e
  rw [e] at b
  have g : gap y a=6 ∨ gap y a=10 := by unfold gap; split <;> simp
  unfold clock at b
  have mismatch : ¬ (0<t-a ∧ t-a<gap y a ↔ t%6 ≠ 0) := fun e => b (by simp only [e])
  refine ⟨a,?_,?_,z,?_,fun u hu => before u (by unfold a at *; omega)⟩ <;>
    unfold a at * <;> omega

def Remaining (q b H : Nat) := ∀ y, Locked (q+135) b y →
  (∃ j, 156≤j ∧ j+6<q-56 ∧ readBit y j=false ∧ MixedClock.gap y j=10 ∧
    ∀ i, i<j+6 → readBit y i=clock i) → ¬SurvivesTo y H

theorem mass_iff : MassDiverges ↔ ∀ b∈tips, ∀ p, p<16 → ∀ M, ∃ m H,
    M≤m ∧ Remaining (width p m) b H := by
  constructor
  · intro md b _ p _ M
    obtain ⟨H,ok⟩ := stabilize ((b+1)*2^(width p M+135))
    refine ⟨M,H,Nat.le_refl _,?_⟩
    intro y band _ s
    have top := band.1
    rw [Nat.shiftRight_eq_div_pow] at top
    have small : y<(b+1)*2^(width p M+135) :=
      (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mp (by omega)
    obtain ⟨T,dead⟩ := finite_seeds_terminate_iff_mass_diverges.mpr md y
    exact dead (ok y small s T)
  intro tests
  apply finite_seeds_terminate_iff_mass_diverges.mp
  intro x
  apply Classical.byContradiction
  intro bad
  have live : Immortal x := fun H => Classical.byContradiction (fun e => bad ⟨H,e⟩)
  obtain ⟨s,b,lo,hi,even,tip,a⟩ := phase (nonzero live)
  let p := (x.log2+s-1799+9)%16
  have hp : p<16 := by unfold p;omega
  obtain ⟨m,H,l,test⟩ := tests b tip p hp (x.log2+s)
  let q := width p m
  have lim := limits p m hp
  have large : x.log2+s≤q ∧ q%16=(x.log2+s-1799+9)%16 := ⟨Nat.le_trans l lim.1,lim.2.2.1⟩
  let t := q+135+1799-x.log2
  have band : iter F t x >>> (q+135)=b := by
    have f := a t (by unfold t;omega) (by unfold t;omega)
    rwa [show x.log2+t-1799=q+135 by unfold t;omega] at f
  obtain ⟨y,top,ok,pre⟩ := begin_run (H:=H+q+29) live (by unfold t;omega)
    (by unfold t;omega) (by unfold t;omega) band tip
  have deep : y >>> q ∈ bands := List.mem_append.mpr (.inr (by
    have z := top.2
    rwa [Nat.add_sub_cancel] at z))
  apply test y top (firstTen ok pre _) (survivesTo_mono (by omega) ok)
  apply Classical.byContradiction
  intro no
  have r : start (m+1)+56≤q ∧ q≤start (m+1)+71 := lim.2.2.2
  apply mixed (m:=m+1) (q:=q) (by omega) (by omega) deep _ (survivesTo_mono (by omega) ok)
  intro i lt
  by_cases small : i<162
  · exact pre i small
  exact Classical.byContradiction (fun h => no ⟨i,by omega,h⟩)
#print axioms mass_iff
end WaveReturn
