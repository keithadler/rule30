import RepeatDeadline
import ReverseCut
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Frame80 MixedClock
namespace FreePrefix
abbrev Word := List Bool

def Safe (a : Nat) (w : Word) : Prop := ∀ i, w[i]?=some false →
  w[i+6]?=some (decide (a=10)) → w[i+a+6]?≠some (decide (a=10))

def Ready (a : Nat) (w : Word) := w[0]?=some false ∧ accept w=true ∧ Safe a w

private theorem push {a : Nat} {v w : Word} (blk : v=block6 ∨ v=block10)
    (r : Ready a w) (good : (v++w)[6]?=some (decide (a=10)) →
       (v++w)[a+6]?≠some (decide (a=10))) : Ready a (v++w) := by
  have hw : w≠[] := by intro h; have := r.1; simp [h] at this
  have blocks : Blocks v := by
    rcases blk with rfl|rfl
    · exact .six .empty
    · exact .ten .empty
  refine ⟨by rcases blk with rfl|rfl <;> rfl,(OddDescent.glue v blocks w r.2.1 hw).1,?_⟩
  intro i z
  by_cases h : i<v.length
  · have l : i=0 := by
      rw [List.getElem?_append_left h] at z
      have law : ∀ k : Fin 10, (block6[k.val]?=some false ∨
          block10[k.val]?=some false) → k.val=0 := by decide +kernel
      have lim : v.length≤10 := by rcases blk with rfl|rfl <;> decide
      exact law ⟨i,by omega⟩ (by rcases blk with rfl|rfl;exact Or.inl z;exact Or.inr z)
    subst i; simpa using good
  have e : v.length≤i := by omega
  rw [List.getElem?_append_right e] at z
  rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),
      show i+6-v.length=i-v.length+6 by omega,
      show i+a+6-v.length=i-v.length+a+6 by omega]
  exact r.2.2 _ z

def piece (a : Nat) := if a=6 then block6 else block10
def Opp (a b : Nat) := (a=6 ∧ b=10) ∨ (a=10 ∧ b=6)

theorem addOther {a b : Nat} (ab : Opp a b) {w : Word} (r : Ready a w) :
    Ready a (piece b++w) := by
  apply push (by rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide) r
  intro e
  rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · change some true=some false at e; contradiction
  · change w[0]?=some true at e; rw [r.1] at e; contradiction

theorem addBoth {a b : Nat} (ab : Opp a b) {w : Word} (r : Ready a w) :
    Ready a (piece a++(piece b++w)) := by
  apply push (by rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide) (addOther ab r)
  intro _
  rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (by decide : some true ≠ some false)
  · change w[0]?≠some true; rw [r.1]; decide

theorem pad {a b : Nat} (ab : Opp a b) (n : Nat) : ∃ w, n≤w.length ∧ Ready a w := by
  induction n with
  | zero =>
    refine ⟨[false],by decide,rfl,rfl,?_⟩
    intro i _ h
    rw [List.getElem?_eq_none (by simp)] at h
    contradiction
  | succ n ih =>
    obtain ⟨w,l,r⟩ := ih
    exact ⟨_,by rw [List.length_append]; have p : 0<(piece b).length := by
                  unfold piece; split <;> decide
                omega,addOther ab r⟩

def Forked (a L r : Nat) (w z : Word) := Ready a w ∧ Ready a z ∧
  L≤w.length ∧ L≤z.length ∧ w.take r=z.take r ∧ w[r]?≠z[r]?

theorem tails {a b : Nat} (ab : Opp a b) (L m : Nat) :
    ∃ w z, Forked a L (16*m+6) w z := by
  induction m with
  | zero =>
    obtain ⟨w,l,r⟩ := pad ab L
    refine ⟨_,_,addBoth ab r,addOther ab r,by simp only [List.length_append];omega,
      by rw [List.length_append];omega,?_,?_⟩
    · rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (by decide : some false≠some true)
    · change some true≠w[0]?; rw [r.1]; decide
  | succ m ih =>
    obtain ⟨w,z,f,g,l,h,e,n⟩ := ih
    let p := piece a++piece b
    have len : p.length=16 := by rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    refine ⟨p++w,p++z,by rw [show p=piece a++piece b from rfl,List.append_assoc];exact addBoth ab f,
      by rw [show p=piece a++piece b from rfl,List.append_assoc];exact addBoth ab g,
      by rw [List.length_append];omega,by rw [List.length_append];omega,?_,?_⟩
    · simp only [List.take_append,len,show 16*(m+1)+6-16=16*m+6 by omega,e]
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
        show 16*(m+1)+6-p.length=16*m+6 by omega]
    exact n

theorem front {v : Nat} (mem : v∈Odd80.codes) (d : Nat) (len : d=94 ∨ d=102) :
    ∃ p, Blocks p ∧ p.length=d ∧ p.take 80=trace v 80 ∧
      ∀ i, 98≤i → i<d → p[i]?≠some false := by
  obtain ⟨w,hw,l,init⟩ := Odd80.init mem
  have a : Blocks (past w) := by
    unfold past; rw [List.append_assoc]; exact .ten (.six hw)
  rcases len with rfl|rfl
  · refine ⟨past w++(block10++block10),Odd80.combine a (.ten (.ten .empty)),?_,?_,?_⟩
    · rw [List.length_append,l]; decide
    · rw [List.take_append,List.take_of_length_le (by omega),l,init];rfl
    intro i h g; omega
  let f := block6++(block6++(block6++block10))
  have c : Blocks f := .six (.six (.six (.ten .empty)))
  refine ⟨past w++f,Odd80.combine a c,?_,?_,?_⟩
  · rw [List.length_append,l];decide
  · rw [List.take_append,List.take_of_length_le (by omega),l,init];rfl
  intro i h g
  rw [List.getElem?_append_right (by omega),l]
  rcases (show i-74=24 ∨ i-74=25 ∨ i-74=26 ∨ i-74=27 by omega) with h|h|h|h <;>
    rw [h] <;> decide

private theorem fill {h k : Nat} (head : h∈reps) (wide : 99≤k)
    (w : Word) (l : k-99≤w.length) :
    ∃ x, x≠0 ∧ x.log2=k ∧ x >>> (k-99)=h ∧ trace x (k-99)=w.take (k-99) := by
  let q := k-99
  let z := seedOfTrace (w.take q)
  have ⟨small,tr⟩ := seedOfTrace_spec (w.take q)
  rw [List.length_take,Nat.min_eq_left l] at small tr
  have bounds : 2^99≤h ∧ h<2^100 := by
    simp only [reps,List.mem_cons,List.not_mem_nil,or_false] at head
    rcases head with rfl|rfl <;> decide +kernel
  let x := Repeat84.join q z h
  have lo : 2^k≤x := by
    have e := Nat.mul_le_mul_left (2^q) bounds.1
    rw [← Nat.pow_add,show q+99=k by unfold q;omega] at e
    exact Nat.le_trans e (Nat.le_add_left _ _)
  have nz : x≠0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) lo)
  have hi : x<2^(k+1) := by
    rw [show k+1=q+100 by unfold q;omega]; exact Repeat84.join_lt small bounds.2
  refine ⟨x,nz,(Nat.log2_eq_iff nz).mpr ⟨lo,hi⟩,Repeat84.drop q z h small,?_⟩
  have e : trace x q=trace z q :=
    (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mpr
      (by rw [show x=Repeat84.join q z h from rfl,Repeat84.crop])
  exact e.trans tr

private theorem read {x q i : Nat} {w : Word} (eq : trace x q=w.take q) (l : i<q) :
    w[i]?=some (readBit x i) := by
  rw [← List.getElem?_take_of_lt l,← eq,
      List.getElem?_eq_getElem (by rw [trace_length]; exact l),trace_getElem _ _ _ l]
  rfl

theorem construct {h k v a b H : Nat} {p w : Word} (head : h∈reps)
    (mem : v∈Odd80.codes) (ab : Opp a b) (wide : 179≤k) (room : H≤k-99)
    (long : k≤w.length) (hp : Blocks p) (front : p.take 80=trace v 80)
    (off : ∀ i, 98≤i → i<p.length → p[i]?≠some false) (r : Ready a w) :
    ∃ x, FrameTo k h v x H ∧ ¬Reject x a H ∧ trace x (k-99)=(p++w).take (k-99) := by
  obtain ⟨x,nz,size,top,eq⟩ := fill (k:=k) head (by omega) (p++w) (by rw [List.length_append]; omega)
  have low : trace x 80=trace v 80 := by
    have z : 80≤p.length := by have := congrArg List.length front; rw [List.length_take,trace_length] at this; omega
    rw [← trace_take x 80 (k-99) (by omega),eq,List.take_take,Nat.min_eq_left (by omega),
      List.take_append_of_le_length z,front]
  have code := (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mp low
  rw [Nat.mod_eq_of_lt (Odd80.codeFacts.2.2 v mem).1] at code
  have ok : SurvivesTo x H := by
    apply survivesTo_mono room
    unfold SurvivesTo
    rw [eq]
    have f := (OddDescent.glue _ hp _ r.2.1 (by intro e;have := r.1; simp [e] at this)).1
    apply accept_append_left _ ((p++w).drop (k-99))
    rwa [List.take_append_drop]
  refine ⟨x,⟨nz,size,top,code,ok⟩,?_,eq⟩
  rintro (bad|⟨t,l,j,y,g,u⟩)
  · exact bad ok
  have first := read eq (show t<k-99 by omega)
  rw [y] at first
  have tl : p.length≤t := by
    apply Nat.le_of_not_gt; intro lt
    rw [List.getElem?_append_left lt] at first
    exact off t l lt first
  have bit (i : Nat) (step : gap x i=a) : readBit x (i+6)=decide (a=10) := by
    unfold gap at step
    split at step
    · rename_i e; simp [e,← step]
    rename_i e; simp [e,← step]
  have lim : a≤10 := by unfold Opp at ab;omega
  rw [MixedClock.advance,g] at u
  have f := (read eq (show t+6<k-99 by omega)).trans (congrArg some (bit t g))
  have h := (read eq (show t+a+6<k-99 by omega)).trans (congrArg some (bit (t+a) u))
  rw [List.getElem?_append_right tl] at first
  rw [List.getElem?_append_right (by omega),show t+6-p.length=t-p.length+6 by omega] at f
  rw [List.getElem?_append_right (by omega),show t+a+6-p.length=t-p.length+a+6 by omega] at h
  exact r.2.2 _ first f h

theorem pair {i j h v H a b : Nat} (head : h∈reps) (mem : v∈Odd80.codes) (ab : Opp a b)
    (n : Nat) (lo : 200+8*n≤i) (lt : i<j) (room : H+99≤i) :
    ∃ x z, FrameTo i h v x H ∧ FrameTo j h v z H ∧
      ¬Reject x a H ∧ ¬Reject z a H ∧ SplitAt x z (100+8*n) := by
  let d := 94+8*(n%2)
  obtain ⟨p,hp,len,f,o⟩ := front mem d (by unfold d;omega)
  obtain ⟨w,u,r,s,l,k,e,g⟩ := tails ab j (n/2)
  rw [← len] at o
  obtain ⟨x,hx,nx,ex⟩ := construct (k:=i) (H:=H) head mem ab (by omega) (by omega) (by omega) hp f o r
  obtain ⟨z,hz,nz,ez⟩ := construct (k:=j) (H:=H) head mem ab (by omega) (by omega) k hp f o s
  have cut : 100+8*n-p.length=16*(n/2)+6 := by unfold d at len; omega
  have small : p.length≤100+8*n := by omega
  refine ⟨x,z,hx,hz,nx,nz,spatial ?_ ?_⟩
  · rw [← trace_take x _ (i-99) (by omega),← trace_take z _ (j-99) (by omega),ex,ez,
        List.take_take,List.take_take,Nat.min_eq_left (by omega),Nat.min_eq_left (by omega),
        List.take_append,List.take_append,cut,e]
  intro same
  have X := read ex (show 100+8*n<i-99 by omega)
  have Z := read ez (show 100+8*n<j-99 by omega)
  rw [List.getElem?_append_right small,cut,same] at X
  rw [List.getElem?_append_right small,cut] at Z
  exact g (X.trans Z.symm)

/-- Testing only free bits cannot clear a single four-index screen. -/
theorem screen_floor {a b n H : Nat} (ab : Opp a b) (lo : 200≤n)
    (test : ScreenAt a n H) : n<H+99 := by
  apply Nat.lt_of_not_ge
  intro room
  obtain ⟨x,z,⟨nz,size,top,low,_⟩,_,no,_,_⟩ := pair
    (h:=992145261121046494135603373358) (v:=code) (i:=n) (j:=n+8)
    (by decide +kernel) (by decide +kernel) ab 0 (by omega) (by omega) room
  exact no (test 0 (by decide) rfl _ (by decide +kernel : 992145261121046494135603373358∈reps)
    x ⟨by rw [← size];exact Nat.lt_log2_self,nz,size,low,top⟩)

theorem count_lower (a n : Nat) : n ≤ 16*countBlocks a n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [countBlocks]
    split
    · omega
    have c : 0<cost a 6 ∧ cost a 6≤16 := by unfold cost; split <;> omega
    have f := ih (n-cost a 6) (by omega)
    have p := index_bound a 0 0 (n-cost a 10)
    omega

theorem chain_floor {a b s N H h : Nat} (ab : Opp a b) (head : h∈reps)
    (late : 200≤s) (test : MixedClock.Block a s N H h) :
    4*s+2*radius a N < H+8*N+107 := by
  apply Nat.lt_of_not_ge
  intro room
  let i := 4*s+2*radius a N-8*N-8
  have rad : 8≤radius a N := by
    have := index_bound a 0 0 (8*N+3)
    unfold radius;omega
  have width : 8*N+3 ≤ radius a N := by
    have := count_lower a (8*N+3)
    unfold radius; omega
  have l : s≤i := by unfold i; omega
  obtain ⟨u,le,v,mem,ban⟩ := test i (i+8) 100 l (by omega) (by unfold i;omega)
      (by omega) (by omega) (by decide) (by decide) (by decide)
  obtain ⟨x,z,hx,hz,nx,nz,sp⟩ := pair (i:=i+8*u) (j:=i+8+8*u) (H:=H) head mem ab
    (N-u) (by unfold i;omega) (by omega) (by unfold i;omega)
  exact ban x z hx hz nx nz sp
theorem unrestricted_floor {s N H h : Nat} (head : h∈reps)
    (late : 200≤s) (test : MixedClock.Block 0 s N H h) :
    4*s+2*radius 0 N < H+8*N+107 := by
  apply Nat.lt_of_not_ge
  intro room
  let i := 4*s+2*radius 0 N-8*N-8
  have rad : 8≤radius 0 N ∧ 8*N+3≤radius 0 N := by
    have := index_bound 0 0 0 (8*N+3)
    have := count_lower 0 (8*N+3)
    unfold radius;omega
  obtain ⟨u,le,v,mem,ban⟩ := test i (i+8) 100 (by unfold i;omega) (by omega) (by unfold i;omega)
      (by omega) (by omega) (by decide) (by decide) (by decide)
  obtain ⟨x,z,hx,hz,_,_,sp⟩ := pair (i:=i+8*u) (j:=i+8+8*u) (H:=H) head mem
    (a:=6) (b:=10) (Or.inl ⟨rfl,rfl⟩) (N-u) (by unfold i;omega) (by omega) (by unfold i;omega)
  have safe (y : Nat) (live : SurvivesTo y H) : ¬Reject y 0 H := by
    rintro (bad|⟨t,_,_,_,g,_⟩)
    · exact bad live
    have := sizeGap y t
    omega
  exact ban x z hx hz (safe x hx.2.2.2.2) (safe z hz.2.2.2.2) sp
#print axioms unrestricted_floor
#print axioms pair
#print axioms screen_floor
#print axioms chain_floor
end FreePrefix
