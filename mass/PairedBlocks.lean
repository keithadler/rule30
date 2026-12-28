import GapComplexity
import SharedPair
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier MixedClock GapBalance Frame80

namespace FactorGrowth
set_option maxHeartbeats 4000000

/-- Symbols stand for arbitrary fixed d-tick observation blocks.
No injectivity or legality condition is needed. -/
def BlocksAt (y t d B : Nat) (f : Nat → Nat) :=
  ∀ i j, i<B → j<B → f i=f j →
    ∀ k, k<d → readBit y (t+d*i+k)=readBit y (t+d*j+k)

theorem copied {y t d B i j n : Nat} {f : Nat → Nat}
    (c : BlocksAt y t d B f) (a : i+n≤B) (b : j+n≤B) (e : EqAt f i j n) :
    ∀ k, k<d*n → readBit y (t+d*i+k)=readBit y (t+d*j+k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro k l
    rw [Nat.mul_succ] at l
    by_cases h : k<d*n
    · exact ih (by omega) (by omega) (fun z hz => e z (by omega)) k h
    have x := c (i+n) (j+n) (by omega) (by omega) (e n (by omega)) (k-d*n) (by omega)
    rw [Nat.mul_add,Nat.mul_add d j,
      show t+(d*i+d*n)+(k-d*n)=t+d*i+k by omega,
      show t+(d*j+d*n)+(k-d*n)=t+d*j+k by omega] at x
    exact x

theorem uniform {y t d K N : Nat} {f : Nat → Nat} (nz : y≠0) (pos : 0<d)
    (bits : ∀ i, f i≤1) (cap : y.log2+t≤d*K) (size : 80*(K+1)≤N)
    (c : BlocksAt y t d (33*N/10) f) :
    Rich f (23*N/10) N (N+N/10+1) := by
  apply uncut (B:=33*N/10) (by omega)
  apply tenth _ size
  intro i j n lt e
  apply Nat.le_of_not_gt
  intro big
  have h := inside bits lt e (by omega)
  have g := copied c (by omega : i+n≤_) h ((cut (by omega) h).mp e)
  have l := Nat.mul_lt_mul_of_pos_left lt pos
  obtain ⟨k,s,ne⟩ := distinguish nz (by omega : t+d*i<t+d*j)
  have grow := Nat.mul_lt_mul_of_pos_left big pos
  rw [Nat.mul_add] at grow
  exact ne (g k (by omega))

/-- Each 44-tick word has a disjoint pair with the same nonempty
interior (6). The symbol chooses the order of the two halves. -/
def orderWord (c : Nat) : List Bool :=
  if c=0 then motif else block10++block6++block10++block6++block6++block6

def Orders (y t B : Nat) (f : Nat → Nat) :=
  ∀ i, i<B → trace (iter F (t+44*i) y) 44=orderWord (f i)

theorem order_blocks {y t B : Nat} {f : Nat → Nat} (c : Orders y t B f) :
    BlocksAt y t 44 B f := by
  intro i j a b e k h
  have eq := (c i a).trans ((congrArg orderWord e).trans (c j b).symm)
  have u := congrArg (fun w : List Bool => w[k]?) eq
  rw [List.getElem?_eq_getElem (by rw [trace_length];omega),
    List.getElem?_eq_getElem (by rw [trace_length];omega),
    trace_getElem _ _ _ h,trace_getElem _ _ _ h,← iter_F_add,← iter_F_add] at u
  exact Option.some.inj u

theorem paired_failure {y t K N : Nat} {f : Nat → Nat} (nz : y≠0)
    (bits : ∀ i, f i≤1) (cap : y.log2+t≤44*K) (size : 80*(K+1)≤N)
    (few : ¬Rich f (23*N/10) N (N+N/10+1)) : ¬Orders y t (33*N/10) f :=
  fun h => few (uniform nz (by decide) bits cap size (order_blocks h))
#print axioms uniform
#print axioms paired_failure

theorem order_valid (c : Nat) : Blocks (orderWord c) ∧ (orderWord c).length=44 := by
  unfold orderWord
  split
  · exact motif_ok
  exact ⟨.ten (.six (.ten (.six (.six (.six .empty))))),rfl⟩

theorem order_pair {y a c : Nat} (tr : trace (iter F a y) 44=orderWord c)
    (close : readBit y (a+44)=false) :
    readBit y a=false ∧ Pair (tens y a) 6 := by
  have get (i : Nat) (h : i<44) : (orderWord c)[i]?=some (readBit y (a+i)) := by
    rw [← tr,List.getElem?_eq_getElem (by rw [trace_length];omega),
      trace_getElem _ _ _ h,← iter_F_add]
    rfl
  by_cases e : c=0
  · have r : trace (iter F a y) 41=motif.take 41 := by
      rw [← trace_take _ 41 44 (by decide),tr,e];rfl
    obtain ⟨z,u,v,w,x,d,g⟩ := motif_shared r
    refine ⟨z,3,0,1,by decide,by decide,by decide,x,g,u,w,?_,?_⟩
    · intro k hk;rw [show k=0 by omega];exact d.trans v.symm
    intro k hk;rw [show k=0 by omega]
  have z : readBit y a=false := by
    have h := get 0 (by decide);rw [orderWord,ite_eq_right e] at h
    exact Option.some.inj h.symm
  have h (i : Nat) (hi : i<44) :
      (block10++block6++block10++block6++block6++block6)[i]?=some (readBit y (a+i)) := by
    rw [← get i hi,orderWord,ite_eq_right e]
  have b0 : readBit y (a+6)=true := Option.some.inj (h 6 (by decide)).symm
  have b1 : readBit y (a+16)=false := Option.some.inj (h 16 (by decide)).symm
  have b2 : readBit y (a+22)=true := Option.some.inj (h 22 (by decide)).symm
  have b3 : readBit y (a+32)=false := Option.some.inj (h 32 (by decide)).symm
  have b4 : readBit y (a+38)=false := Option.some.inj (h 38 (by decide)).symm
  refine ⟨z,0,3,1,by decide,by decide,by decide,?_,?_,?_,?_,?_,?_⟩
  all_goals try intro k hk;rw [show k=0 by omega]
  all_goals simp [tens,atGap,MixedClock.advance,gap,Nat.add_assoc,b0,b1,b2,b3,b4,close]
end FactorGrowth
