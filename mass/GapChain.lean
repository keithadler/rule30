import SplitTable
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier MixedClock GapBalance FactorGrowth
namespace Weighted
set_option maxHeartbeats 5000000
variable {y t s : Nat}

structure Run (y t s : Nat) : Prop where
  nz : y≠0
  z : readBit y t=false
  big : 4≤s
  size : y.log2+t≤2*s
  live : SurvivesTo y (t+19010*s+1)

theorem value (y t i : Nat) : gap y (atGap y t i)=6+4*tens y t i := by
  have := sizeGap y (atGap y t i)
  unfold tens;split <;> omega

theorem fork (h : Run y t s) {n : Nat} (hi : n≤600*s)
    (lack : ¬Rich (tens y t) (1301*s) n (n+(51*s-51)+1)) :
    ∃ J, n≤J ∧ 6*J≤16*(n+(51*s-51))+2*s ∧
      ∀ l, l≤n → J-l≤1301*s → Split (tens y t) (1301*s) (J-l) l := by
  have := h.big
  have bound := h.size
  obtain ⟨i,j,lt,hj,eq⟩ := collision lack (by omega)
  let a := atGap y t i
  let b := atGap y t j
  have l : a<b := by
    have r := (span y a (j-i)).1
    unfold a at *
    rw [← joinGap,Nat.add_sub_of_le (by omega : i≤j)] at r
    omega
  have hb : b≤t+10*j := (span y t j).2
  obtain ⟨m,e,u,d⟩ := splitGap h.nz l
    (zeroAt h.z i (survivesTo_mono (by change a+11≤_;omega) h.live))
    (zeroAt h.z j (survivesTo_mono (by change b+11≤_;omega) h.live))
    (survivesTo_mono (by omega) h.live)
  unfold a b at d e
  rw [← joinGap,← joinGap,value,value] at d
  have nm : n≤m := by
    apply Nat.le_of_not_gt
    intro bad
    rw [eq m bad] at d
    contradiction
  have low := (span y b m).1
  refine ⟨j+m,by omega,by omega,?_⟩
  intro k hk small
  refine ⟨small,i+m-k,by omega,?_,?_⟩
  · intro v hv
    have r := e (m-k+v) (by omega)
    rw [← joinGap,← joinGap,value,value,show i+(m-k+v)=i+m-k+v by omega,
      show j+(m-k+v)=j+m-k+v by omega] at r
    omega
  rw [Nat.sub_add_cancel (by omega : k≤j+m),Nat.sub_add_cancel (by omega : k≤i+m)]
  omega

theorem small_table (h : Run y t s) (few : ¬Rich (tens y t) (1301*s) (600*s) (600*s+(51*s-51)+1)) :
    ∃ J, 432*s≤J ∧ J≤1301*s ∧ Table (tens y t) (1301*s) J (432*s) ((51*s-51)) := by
  have down (n : Nat) (hi : n≤600*s) : ¬Rich (tens y t) (1301*s) n (n+(51*s-51)+1) := by
    generalize hd : 600*s-n=d
    induction d generalizing n with
    | zero =>
      rw [show n=600*s by omega]
      exact few
    | succ d ih =>
      have next := ih (n+1) (by omega) (by omega)
      obtain ⟨J,low,high,S⟩ := fork h (by omega) next
      intro rich
      apply next
      exact restrict (grow rich (S n (by omega) (by omega))) (by omega)
  obtain ⟨J,lo,hi,u⟩ := fork h (by omega) (down (432*s) (by omega))
  -- The later mismatch is still inside the allowed start range.
  have ok : J≤1301*s := by omega
  obtain ⟨d,le,_,len,idx,use⟩ := table (J:=J) (n:=432*s) (D:=(51*s-51))
    (fun l hl => u l (by omega) (by omega)) (fun l hl => down l (by omega))
  refine ⟨J,lo,ok,len,idx,?_⟩
  intro l hl i f
  rcases use l hl i f with b|⟨k,hk,e,r⟩
  · exact .inl b
  exact .inr ⟨k,by omega,e,r⟩
end Weighted
