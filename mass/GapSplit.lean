import GapAlign
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier MixedClock GapBalance FactorGrowth
namespace Weighted
set_option maxHeartbeats 6000000
variable {y t s a b L i j n : Nat}

theorem walk (h : Run y t s) (x : Anchor y t a i)
    (ca : a+L+16≤t+19010*s) (cb : b+L+16≤t+19010*s)
    (large : 9≤L) (off : atGap y t i+b=atGap y t j+a)
    (same : Ident y (atGap y t i) (atGap y t j) (a+L-atGap y t i))
    (ne : readBit y (a+L)≠readBit y (b+L)) :
    ∃ n, EqAt (tens y t) i j n ∧ tens y t (i+n)≠tens y t (j+n) ∧
      atGap y t (i+n)+6=a+L ∧ atGap y t (j+n)+6=b+L := by
  have first := x.hi
  suffices go : ∀ d m, EqAt (tens y t) i j m →
      atGap y t (i+m)+d=a+L → atGap y t (j+m)+d=b+L →
      ∃ n, EqAt (tens y t) i j n ∧ tens y t (i+n)≠tens y t (j+n) ∧
        atGap y t (i+n)+6=a+L ∧ atGap y t (j+n)+6=b+L from
    go (a+L-atGap y t i) 0 (by intro k hk;omega) (by rw [Nat.add_zero];omega)
      (by rw [Nat.add_zero];omega)
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro m prev ed fd
    let u := atGap y t (i+m)
    let v := atGap y t (j+m)
    change u+d=a+L at ed
    change v+d=b+L at fd
    have l : u≥atGap y t i := by unfold u;rw [joinGap];have := span y (atGap y t i) m;omega
    have ox : SurvivesTo y (u+11) := survivesTo_mono (by omega) h.live
    have oy : SurvivesTo y (v+11) := survivesTo_mono (by omega) h.live
    have px := gap_spec ox (zeroAt h.z (i+m) ox)
    have py := gap_spec oy (zeroAt h.z (j+m) oy)
    have gx : gap y u=6+4*tens y t (i+m) := value _ _ _
    have gy : gap y v=6+4*tens y t (j+m) := value _ _ _
    by_cases small : d≤6
    · rw [← ed,← fd,px d (by omega),py d (by omega)] at ne
      have bad : ¬(0<d ∧ d<gap y u ↔ 0<d ∧ d<gap y v) :=
        fun e => ne (by rw [decide_eq_decide];exact e)
      exact ⟨m,prev,by omega,by change u+6=_;omega,by change v+6=_;omega⟩
    have eq := same (u+6-atGap y t i) (by omega)
    rw [show atGap y t i+(u+6-atGap y t i)=u+6 by omega,
        show atGap y t j+(u+6-atGap y t i)=v+6 by omega] at eq
    have g : gap y u=gap y v := by unfold gap;rw [eq]
    have lt : gap y u<d := by
      apply Nat.lt_of_not_ge
      intro e
      apply ne
      rw [← ed,← fd,px d e,py d (by omega),g]
    refine ih (d-gap y u) (by omega) (m+1) ?_ ?_ ?_
    · intro k hk
      by_cases e : k=m
      · subst k;omega
      exact prev _ (by omega)
    · rw [← Nat.add_assoc,atGap,advance];change u+gap y u+_=a+L;omega
    rw [← Nat.add_assoc,atGap,advance];change v+gap y v+_=b+L;omega

def dur (f : Nat → Nat) (i n : Nat) := 6*n+4*count f i n

structure Code (y t a L i n : Nat) : Prop where
  anchor : Anchor y t a i
  endAt : atGap y t (i+n)+6=a+L
  split : ∃ j, EqAt (tens y t) i j n ∧ tens y t (i+n)≠tens y t (j+n)

theorem make (h : Run y t s) (la : t≤a) (lb : t≤b)
    (ca : a≤t+5184*s+(y.log2+t)) (cb : b≤t+5184*s+(y.log2+t))
    (large : 9≤L) (small : L<2592*s) (same : Ident y a b L)
    (ne : readBit y (a+L)≠readBit y (b+L)) :
    ∃ i n, Code y t a L i n ∧ n<432*s ∧ Split (tens y t) (1301*s) i n := by
  have := h.size
  have := h.big
  obtain ⟨i,j,x,w,off,c⟩ := align h la lb (by omega) (by omega) large same
  obtain ⟨n,e,d,p,q⟩ := walk h x (by omega) (by omega) large off c ne
  have l := x.hi
  have r := w.hi
  have := (span y t i).1
  have := (span y t j).1
  have length := (span y (atGap y t i) n).1
  rw [← joinGap] at length
  have := x.lo
  exact ⟨i,n,⟨x,p,j,e,d⟩,by omega,by omega,j,by omega,e,d⟩
end Weighted
