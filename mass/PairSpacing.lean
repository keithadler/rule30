import SharedPair
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier MixedClock
namespace GapBalance
set_option maxHeartbeats 5000000

/-- Reflection of the observed bits, including both reset endpoints. -/
def Mirror (y a c : Nat) := ∀ t, a≤t → t≤c → readBit y t=readBit y (a+c-t)

/-- Two reflections give a forward translation. The common interval [u,v]
therefore cannot occupy too much time relative to the later reflected end. -/
theorem overlap {y a b c d u v : Nat} (nz : y≠0) (x : Mirror y a c) (z : Mirror y b d)
    (centers : a+c<b+d) (au : a≤u) (bu : b≤u) (uv : u≤v) (vc : v≤c) (vd : v≤d) :
    2*(v-u)<y.log2+(b+d-u) := by
  apply Nat.lt_of_not_ge
  intro bad
  obtain ⟨k,h,ne⟩ := distinguish (a:=a+c-v) (b:=b+d-v) nz (by omega)
  have l : u≤v-k := by omega
  have p := x (v-k) (by omega) (by omega)
  have q := z (v-k) (by omega) (by omega)
  rw [show a+c-(v-k)=a+c-v+k by omega] at p
  rw [show b+d-(v-k)=b+d-v+k by omega] at q
  exact ne (p.symm.trans q)

def Pal (f : Nat → Nat) (i n : Nat) :=
  ∀ k, k<n → f (i+k)=f (i+(n-1-k))

theorem reflect_reset {y t i n : Nat} (p : Pal (tens y t) i n) (k : Nat) (le : k≤n) :
    atGap y t (i+k)+atGap y t (i+(n-k))=atGap y t i+atGap y t (i+n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have bigPow : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
    have prev := ih (by omega)
    have e := p k (by omega)
    have g : gap y (atGap y t (i+k))=gap y (atGap y t (i+(n-1-k))) := by
      have := sizeGap y (atGap y t (i+k))
      have := sizeGap y (atGap y t (i+(n-1-k)))
      unfold tens at e
      split at e <;> split at e <;> omega
    rw [show i+(n-k)=i+(n-1-k)+1 by omega,atGap,advance] at prev
    rw [← Nat.add_assoc i k 1,atGap,advance,show n-(k+1)=n-1-k by omega]
    omega

theorem pal_mirror {y t i n : Nat} (z : readBit y t=false) (p : Pal (tens y t) i n)
    (live : SurvivesTo y (atGap y t (i+n)+11)) :
    Mirror y (atGap y t i) (atGap y t (i+n)) := by
  let a := atGap y t i
  let c := atGap y t (i+n)
  have zero (x : Nat) (lo : a≤x) (hi : x≤c) (e : readBit y x=false) :
      readBit y (a+c-x)=false := by
    have za := zeroAt z i (survivesTo_mono (by change a+11≤c+11;omega) live)
    obtain ⟨k,m,_⟩ := reset_index lo za e (survivesTo_mono (by change x+11≤c+11;omega) live)
    have l : k≤n := by
      have d := (span y (atGap y a n) (k-n)).1
      apply Nat.le_of_not_gt
      intro h
      rw [← joinGap y a n (k-n),Nat.add_sub_of_le (by omega : n≤k),m] at d
      have ec : atGap y a n=c := (joinGap y t i n).symm
      omega
    have r := reflect_reset p k l
    rw [joinGap y t i k,show atGap y (atGap y t i) k=x from m] at r
    change x+atGap y t (i+(n-k))=a+c at r
    rw [show a+c-x=atGap y t (i+(n-k)) by omega]
    exact zeroAt z _ (survivesTo_mono (by change _≤c+11;omega) live)
  intro x lo hi
  change a≤x at lo
  change x≤c at hi
  change readBit y x=readBit y (a+c-x)
  have h := zero x lo hi
  have j := zero (a+c-x) (by omega) (by omega)
  rw [show a+c-(a+c-x)=x by omega] at j
  by_cases e : readBit y x=false
  · exact e.trans (h e).symm
  · have f : readBit y (a+c-x)≠false := fun u => e (j u)
    cases ex : readBit y x <;> cases ey : readBit y (a+c-x) <;> first | rfl | exact False.elim (e ex) | exact False.elim (f ey)


/-- Two overlapping gap palindromes with different centers. -/
theorem spacing {y t i n j m : Nat} (nz : y≠0) (z : readBit y t=false)
    (x : Pal (tens y t) i n) (w : Pal (tens y t) j m)
    (live : SurvivesTo y (atGap y t (j+m)+11))
    (l : atGap y t i ≤ atGap y t j)
    (meet : atGap y t j ≤ atGap y t (i+n))
    (r : atGap y t (i+n) ≤ atGap y t (j+m))
    (diff : atGap y t i+atGap y t (i+n)<atGap y t j+atGap y t (j+m)) :
    2*(atGap y t (i+n)-atGap y t j)<y.log2+atGap y t (j+m) := by
  have h := overlap nz (pal_mirror z x (survivesTo_mono (by omega) live))
    (pal_mirror z w live) diff l (Nat.le_refl _) meet (Nat.le_refl _) r
  omega

theorem wrap {f : Nat → Nat} {i n : Nat} (edges : f i=f (i+n+1))
    (inside : Pal f (i+1) n) : Pal f i (n+2) := by
  intro k hk
  by_cases a : k=0
  · rw [a,show i+0=i by omega,show i+(n+2-1-0)=i+n+1 by omega,edges]
  by_cases b : k=n+1
  · rw [b,show i+(n+1)=i+n+1 by omega,show i+(n+2-1-(n+1))=i by omega,edges]
  have h := inside (k-1) (by omega)
  rwa [show i+1+(k-1)=i+k by omega,show i+1+(n-1-(k-1))=i+(n+2-1-k) by omega] at h

/-- Both witnesses in the forced pair are palindromes in elapsed time. -/
theorem pair_mirrors {y t : Nat} (z : readBit y t=false)
    (live : SurvivesTo y (horizon y t+10)) :
    ∃ i j n, i+n+2≤42*scale y t ∧ j+n+2≤42*scale y t ∧
      (i+n+2≤j ∨ j+n+2≤i) ∧ tens y t i=1 ∧ tens y t j=0 ∧
      EqAt (tens y t) (i+1) (j+1) n ∧
      Mirror y (atGap y t i) (atGap y t (i+(n+2))) ∧
      Mirror y (atGap y t j) (atGap y t (j+(n+2))) := by
  obtain ⟨i,j,n,a,b,c,d,e,f,g,x,p⟩ := forced z (survivesTo_mono (by omega) live)
  have other : Pal (tens y t) (j+1) n := by
    intro k h
    exact (x k h).symm.trans ((p k h).trans (x _ (by omega)))
  refine ⟨i,j,n,a,b,c,d,f,x,pal_mirror z (wrap (d.trans e.symm) p) ?_,
    pal_mirror z (wrap (f.trans g.symm) other) ?_⟩
  · exact survivesTo_mono (by have := (span y t (i+(n+2))).2;unfold horizon;omega) live
  · exact survivesTo_mono (by have := (span y t (j+(n+2))).2;unfold horizon;omega) live
/-- Once two blocks share a start, the longer one must more than double
the shorter one's excess beyond the initial width and start time. -/
theorem nested {y a c d : Nat} (nz : y≠0) (lo : a≤c) (hi : c<d)
    (x : Mirror y a c) (z : Mirror y a d) :
    2*c<y.log2+2*a+d := by
  have h := overlap (u:=a) (v:=c) nz x z (by omega) (by omega) (by omega)
    lo (by omega) (by omega)
  omega

theorem exponential {y a : Nat} (nz : y≠0) (ends : Nat → Nat)
    (big : y.log2+2*a<ends 0) (inc : ∀ i, ends i<ends (i+1))
    (pal : ∀ i, Mirror y a (ends i)) (k : Nat) :
    y.log2+2*a+2^k≤ends k := by
  induction k with
  | zero => rw [Nat.pow_zero];omega
  | succ k ih =>
    have bigPow : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
    have h := nested nz (Nat.le_trans (by omega : a≤y.log2+2*a+2^k) ih) (inc k) (pal k) (pal (k+1))
    rw [Nat.pow_succ];omega

#print axioms nested
#print axioms exponential
#print axioms overlap
#print axioms spacing
#print axioms pair_mirrors
end GapBalance
