import TenMixed
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Endpoint Repeat84 Frame80 Adjacent FiniteTransfer MixedClock
namespace FirstTen
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def width (p m : Nat) := cut m+16+(p+2)%16
theorem limits (p m : Nat) (hp : p<16) :
    m≤width p m ∧ 200≤width p m ∧ width p m%16=p ∧
    cut m+16≤width p m ∧ width p m≤cut m+31 := by
  unfold width
  rw [FirstTen.length]
  simp only [show (2:Nat)^45=35184372088832 by decide]
  omega

def NextTen (z c : Nat) := ∃ j, j+6<c ∧ readBit z j=false ∧ gap z j=10 ∧
    ∀ i, i<j+6 → readBit z i=clock i

theorem second {y c : Nat} (live : Immortal y) (zero : readBit y 0=false)
    (miss : ∃ i, i<c ∧ readBit y i≠clock i) : NextTen y c := by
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
  have l : SurvivesTo y (a+11) := live _
  have e := gap_spec l z (t-a) (by unfold gap a; split <;> omega)
  rw [show a+(t-a)=t by unfold a; omega] at e
  rw [e] at b
  have g : gap y a=6 ∨ gap y a=10 := by unfold gap; split <;> simp
  unfold clock at b
  have mismatch : ¬ (0<t-a ∧ t-a<gap y a ↔ t%6 ≠ 0) := fun e => b (by simp only [e])
  refine ⟨a,?_,z,?_,fun u hu => before u (by unfold a at *; omega)⟩ <;>
    unfold a at * <;> omega

def Remaining (p m b H : Nat) := ∀ y, Locked (width p m+135) b y →
  trace y 166=introWord → NextTen (iter F 166 y) (cut m-166) → ¬SurvivesTo y H

theorem mass_iff : MassDiverges ↔ ∀ b∈tips, ∀ p, p<16 → ∀ M, ∃ m H,
    M≤m ∧ Remaining p m b H := by
  constructor
  · intro md b _ p _ M
    obtain ⟨H,ok⟩ := stabilize ((b+1)*2^(width p M+135))
    refine ⟨M,H,Nat.le_refl _,?_⟩
    intro y band _ _ s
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
  obtain ⟨m,H,l,test⟩ := tests b tip p hp (x.log2+s+18000)
  let q := width p m
  have lim := limits p m hp
  have large : x.log2+s+18000≤q ∧ q%16=(x.log2+s-1799+9)%16 := ⟨Nat.le_trans l lim.1,lim.2.2.1⟩
  let t := q+135+1799-x.log2
  have band : iter F t x >>> (q+135)=b := by
    have f := a t (by unfold t;omega) (by unfold t;omega)
    rwa [show x.log2+t-1799=q+135 by unfold t;omega] at f
  obtain ⟨y,top,tr,iy⟩ := FirstTen.fixed live (by unfold t;omega)
    (by unfold t;omega) (by unfold t;omega) band tip
  have deep : y >>> q ∈ deepTips := by
    have z := top.2
    rwa [Nat.add_sub_cancel] at z
  have miss : ∃ i, i<cut m-166 ∧ readBit (iter F 166 y) i≠clock i := by
    apply Classical.byContradiction
    intro no
    exact deadline (a:=m) lim.2.2.2.1 lim.2.2.2.2 deep tr
      (fun i lt => Classical.byContradiction (fun h => no ⟨i,lt,h⟩)) (iy _)
  have z := MixedClock.reset (iy _) (position tr).2.1
  rw [(position tr).2.2] at z
  exact test y top tr (second (atReset iy (t:=166) z).2 z miss) (iy H)
#print axioms mass_iff
end FirstTen
