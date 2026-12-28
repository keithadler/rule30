import GapSplit
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier MixedClock GapBalance FactorGrowth
namespace Weighted
set_option maxHeartbeats 6000000
variable {y t s a b L i j n m J R : Nat}

theorem Code.time (p : Code y t a L i n) :
    atGap y t i+dur (tens y t) i n+6=a+L := by
  have e := p.endAt
  rw [elapsed] at e
  unfold dur;omega

theorem Code.bounds (p : Code y t a L i n) :
    dur (tens y t) i n+2≤L ∧ L≤dur (tens y t) i n+11 ∧
    (L<dur (tens y t) i n+6 → tens y t i=1) := by
  have := p.time
  have := p.anchor.lo
  have := p.anchor.hi
  exact ⟨by omega,by omega,fun _ => p.anchor.long (by omega)⟩

theorem Code.agree (h : Run y t s) (p : Code y t a L i n) (q : Code y t b L j n)
    (x : i≤1301*s) (w : j≤1301*s) (z : n<432*s) (same : EqAt (tens y t) i j n) :
    Ident y a b L := by
  have oe := p.time
  have pe := q.time
  unfold dur at oe pe
  rw [counts same] at oe
  have off : atGap y t i+b=atGap y t j+a := by omega
  intro k hk
  by_cases left : a+k<atGap y t i
  · rw [p.anchor.left k left,q.anchor.left k (by omega)]
  by_cases right : atGap y t (i+n)≤a+k
  · have e := p.endAt
    have f := q.endAt
    have := h.big
    have := (span y t (i+n)).2
    have := (span y t (j+n)).2
    have px : SurvivesTo y (atGap y t (i+n)+11) := survivesTo_mono (by omega) h.live
    have py : SurvivesTo y (atGap y t (j+n)+11) := survivesTo_mono (by omega) h.live
    let d := a+k-atGap y t (i+n)
    have l : d<6 := by unfold d;omega
    have := sizeGap y (atGap y t (i+n))
    have := sizeGap y (atGap y t (j+n))
    rw [show a+k=atGap y t (i+n)+d by unfold d;omega,
        show b+k=atGap y t (j+n)+d by unfold d;omega,
        gap_spec px (zeroAt h.z _ px) d (by omega),gap_spec py (zeroAt h.z _ py) d (by omega),
        decide_eq_decide]
    omega
  let d := a+k-atGap y t i
  have r := copy (encoded (B:=1901*s) h.z (survivesTo_mono (by omega) h.live))
    (by omega : i+n≤1901*s) (by omega : j+n≤1901*s) same d
    (by unfold d;rw [elapsed] at right;omega)
  have atTime (u : Nat) : start (tens y t) 6 4 t u=atGap y t u := by
    have e := elapsed y t 0 u
    rw [Nat.zero_add,atGap] at e;exact e.symm
  rwa [atTime,atTime,show atGap y t i+d=a+k by unfold d;omega,
    show atGap y t j+d=b+k by unfold d;omega] at r

/-- At a fixed observation length, at most one suffix of the baseline fork
can occur. Partial initial runs of six or more ones are charged to a ten. -/
theorem unique_len (p : Code y t a L i n) (q : Code y t b L j m)
    (x : EqAt (tens y t) i (J-n) n) (w : EqAt (tens y t) j (J-m) m)
    (hi : n≤J) (hj : m≤J) : n≤m := by
  apply Nat.le_of_not_gt
  intro lt
  have u := p.bounds
  have v := q.bounds
  unfold dur at u v
  have sub := GapBalance.add (tens y t) (J-n) (n-m) m
  rw [Nat.sub_add_cancel (by omega : m≤n),show J-n+(n-m)=J-m by omega,
      ← counts x,← counts w] at sub
  have ten := u.2.2 (by omega)
  have first := x 0 (by omega)
  simp only [Nat.add_zero,ten] at first
  have grow := GapBalance.add (tens y t) (J-n) 1 (n-m-1)
  rw [Nat.add_sub_of_le (by omega : 1≤n-m),count,count,Nat.add_zero,← first] at grow
  omega

def Label (y t s J D : Nat) (len idx : Nat → Nat) (a L c : Nat) : Prop :=
  ∃ i n, Code y t a L i n ∧ n<432*s ∧ i≤1301*s ∧
    ((c=L ∧ EqAt (tens y t) i (J-n) n) ∨
      ∃ p d, p<D ∧ d<10 ∧ c=2592*s+10*p+d ∧ len p=n ∧
        L=dur (tens y t) i n+2+d ∧ EqAt (tens y t) i (idx p) n)

theorem same_label {D len idx c M} (h : Run y t s) (high : 432*s≤J)
    (l : L<2592*s) (r : M<2592*s)
    (p : Label y t s J D len idx a L c) (q : Label y t s J D len idx b M c) :
    L=M ∧ Ident y a b L := by
  obtain ⟨i,n,u,nu,iu,e⟩ := p
  obtain ⟨j,m,v,mv,jv,f⟩ := q
  rcases e with ⟨x,w⟩|⟨k,d,_,ld,eq,y1,x1,w⟩ <;>
    rcases f with ⟨z,g⟩|⟨k',d',_,ld',eq',y2,x2,g⟩
  · have a1 : L=M := by omega
    subst a1
    have a2 := unique_len u v w g (by omega) (by omega)
    have a3 := unique_len v u g w (by omega) (by omega)
    rw [show m=n by omega] at v g
    exact ⟨rfl,Code.agree h u v iu jv nu (fun a l => (w a l).trans (g a l).symm)⟩
  · omega
  · omega
  have ke : k=k' := by omega
  subst ke
  have me : m=n := by omega
  subst me
  have same : EqAt (tens y t) i j m := fun a x => (w a x).trans (g a x).symm
  unfold dur at x1 x2
  rw [counts same] at x1
  have le : L=M := by omega
  subst le
  exact ⟨rfl,Code.agree h u v iu jv nu same⟩
end Weighted
