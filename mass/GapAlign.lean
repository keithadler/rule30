import GapChain
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier MixedClock GapBalance FactorGrowth
namespace Weighted
set_option maxHeartbeats 5000000
variable {y t s a b L : Nat}

def Ident (y a b L : Nat) := ∀ k, k<L → readBit y (a+k)=readBit y (b+k)

/-- Anchor at the next reset if at most five ticks away. Otherwise use
the preceding reset, which must start a ten. -/
structure Anchor (y t a i : Nat) : Prop where
  lo : a≤atGap y t i+4
  hi : atGap y t i≤a+5
  long : atGap y t i<a → tens y t i=1
  left : ∀ k, a+k<atGap y t i → readBit y (a+k)=true
  right : ∀ k, atGap y t i+k<a → readBit y (atGap y t i+k)=decide (0<k)

theorem anchor (h : Run y t s) (lo : t≤a) (cap : a+20≤t+19010*s) :
    ∃ i, Anchor y t a i ∧ ∃ q, q<10 ∧ readBit y (a+q)=false ∧
      (∀ k, k<q → readBit y (a+k)=true) ∧
      a+q=atGap y t i+(if q≤5 then 0 else 10) := by
  have loc : ∃ i, atGap y t i≤a ∧ a<atGap y t i+gap y (atGap y t i) := by
    suffices go : ∀ d i, atGap y t i+d=a →
        ∃ j, atGap y t j≤a ∧ a<atGap y t j+gap y (atGap y t j) from
      go (a-t) 0 (by rw [atGap];omega)
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro i e
      have := sizeGap y (atGap y t i)
      by_cases l : d<gap y (atGap y t i)
      · exact ⟨i,by omega,by omega⟩
      exact ih (d-gap y (atGap y t i)) (by omega) (i+1) (by rw [atGap,advance];omega)
  obtain ⟨i,l,r⟩ := loc
  let u := atGap y t i
  let g := gap y u
  change u≤a at l
  change a<u+g at r
  have sz : g=6 ∨ g=10 := sizeGap y u
  have live : SurvivesTo y (u+11) := survivesTo_mono (by omega) h.live
  have z := zeroAt h.z i live
  have rule := gap_spec live z
  change ∀ k, k≤g → readBit y (u+k)=decide (0<k ∧ k<g) at rule
  by_cases e : u=a
  · subst a
    exact ⟨i,⟨by omega,by omega,by intro;omega,by intros;omega,by intros;omega⟩,
      0,by decide,z,by intros;omega,rfl⟩
  let q := u+g-a
  have qeq : a+q=u+g := by unfold q;omega
  have zz : readBit y (a+q)=false := by rw [qeq]; exact reset live z
  have ones (k : Nat) (lt : k<q) : readBit y (a+k)=true := by
    rw [show a+k=u+(a+k-u) by omega,rule _ (by omega),decide_eq_true (by omega)]
  by_cases sh : q≤5
  · have ee : atGap y t (i+1)=a+q := by rw [atGap,advance];exact qeq.symm
    refine ⟨i+1,⟨by omega,by omega,by intro;omega,fun k hk => ones k (by omega),by intros;omega⟩,
      q,by omega,zz,ones,by rw [ite_eq_left sh,ee,Nat.add_zero]⟩
  have ten : g=10 := by omega
  refine ⟨i,⟨by change a≤u+4;omega,by omega,?_,by intros;omega,?_⟩,
    q,by omega,zz,ones,by rw [ite_eq_right sh,qeq,ten]⟩
  · intro _;unfold tens;rw [ite_eq_left ten]
  intro k hk
  change u+k<a at hk
  rw [rule k (by omega),decide_eq_decide];omega

theorem align (h : Run y t s) (la : t≤a) (lb : t≤b)
    (ca : a+20≤t+19010*s) (cb : b+20≤t+19010*s)
    (large : 9≤L) (same : Ident y a b L) :
    ∃ i j, Anchor y t a i ∧ Anchor y t b j ∧ atGap y t i+b=atGap y t j+a ∧
      Ident y (atGap y t i) (atGap y t j) (a+L-atGap y t i) := by
  obtain ⟨i,x,q,l,z,o,e⟩ := anchor h la ca
  obtain ⟨j,w,r,p,d,c,f⟩ := anchor h lb cb
  have qr : q=r := by
    rcases Nat.lt_trichotomy q r with u|u|u
    · have := same q (by omega);rw [z,c _ u] at this;contradiction
    · exact u
    have := same r (by omega);rw [d,o _ u] at this;contradiction
  subst r
  have eq : atGap y t i+b=atGap y t j+a := by omega
  refine ⟨i,j,x,w,eq,?_⟩
  intro k hk
  by_cases early : atGap y t i+k<a
  · rw [x.right k early,w.right k (by omega)]
  have u := same (atGap y t i+k-a) (by omega)
  rwa [show a+(atGap y t i+k-a)=atGap y t i+k by omega,
    show b+(atGap y t i+k-a)=atGap y t j+k by omega] at u
end Weighted
