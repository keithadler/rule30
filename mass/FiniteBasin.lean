import HorizonOrbit
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint FiniteTransfer
namespace CountLift.Finite
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

theorem finite_batch {H i h D Z : Nat} (wide : 99≤i) (head : h∈HeadBand.s100)
    (all : Lift i h D Z) (pos : 1≤H) (live : SurvivesTo Z H) :
    Batch (Row i h D Z H) (tally D) := by
  apply collect (obs:=fun x => trace x D) (unique D)
  intro w mem
  obtain ⟨legal,len⟩ := sound mem
  obtain ⟨x,tr,eq,hi⟩ := all w len
  have sz := size_of_head (u:=x) wide (by rwa [hi])
  refine ⟨x,⟨sz.2,hi,eq,?_⟩,tr⟩
  unfold SurvivesTo
  rw [trace_add,tr,eq]
  exact (OddDescent.glue w legal _ live (by intro e; have := trace_length Z H; rw [e,List.length_nil] at this;omega)).1

def Rows (E l u T Z x : Nat) :=
  l≤x.log2 ∧ x.log2<u ∧ iter F (T-x.log2) x=Z ∧ SurvivesTo x (E-x.log2)

def AtLeast (E l u T Z n : Nat) := ∃ m, n≤m ∧ Batch (Rows E l u T Z) m

theorem base {E : Nat} (l T Z : Nat) : AtLeast E l l T Z 0 :=
  ⟨0,Nat.le_refl _,[],by simp,by simp,by simp⟩

theorem combine {E l u v T Z a b : Nat} (lo : l≤u) (hi : u≤v)
    (left : AtLeast E l u T Z a) (right : AtLeast E u v T Z b) : AtLeast E l v T Z (a+b) := by
  obtain ⟨m,p,xs,d,e,h⟩ := left
  obtain ⟨n,q,ys,f,g,j⟩ := right
  refine ⟨m+n,by omega,xs++ys,List.nodup_append.mpr ⟨d,f,?_⟩,by rw [List.length_append,e,g],?_⟩
  · intro x hx y hy eq
    subst y
    exact Nat.not_lt_of_ge (j x hy).1 (h x hx).2.1
  intro x hx
  rcases List.mem_append.mp hx with a|b
  · obtain ⟨r,s,z⟩ := h x a
    exact ⟨r,by omega,z⟩
  obtain ⟨r,s,z⟩ := j x b
  exact ⟨by omega,s,z⟩

theorem chunk {E y i d h T : Nat} (wide : y.log2+99≤i)
    (lo : 132≤d) (hi : d≤140) (even : d%2=0) (head : h∈reps)
    (z : SurvivesTo (iter F (i+332+d-y.log2) y) (E-(i+332+d))) (enough : T<E)
    (lift : Lift i h (332+d) (iter F (i+332+d-y.log2) y)) (late : i+472≤T) :
    AtLeast E i (i+16) T (iter F (T-y.log2) y) 869922706427835735 := by
  rw [← quota8]
  suffices aux : ∀ j, j≤8 → AtLeast E i (i+2*j) T (iter F (T-y.log2) y) (quota j) from
    aux 8 (by decide)
  intro j
  induction j with
  | zero => intro _;exact base _ _ _
  | succ j ih =>
    intro small
    rw [quota]
    apply combine (u:=i+2*j) (by omega) (by omega) (ih (by omega))
    obtain ⟨a,ha,p⟩ := shorten (by omega) head lift (r:=2*j) (by omega) (by omega)
    obtain ⟨xs,nd,len,ok⟩ := finite_batch (by omega) ha p (by omega) z
    refine ⟨_,compare (j:=j) (by omega) lo hi even,xs,nd,len,?_⟩
    intro x hx
    obtain ⟨sz,_,eq,live⟩ := ok x hx
    refine ⟨by omega,by omega,?_,survivesTo_mono (by omega) live⟩
    rw [show T-x.log2=(332+d-2*j)+(T-(i+332+d)) by omega,iter_F_add,eq,
      ← iter_F_add,show i+332+d-y.log2+(T-(i+332+d))=T-y.log2 by omega]

theorem chain {y L : Nat} (nz : y≠0) (live : SurvivesTo y L) :
    ∃ i, y.log2+24798≤i ∧ i≤y.log2+24812 ∧ ∀ offset n T, i+16*offset+16*n+456≤T → T<L+y.log2 →
      AtLeast (L+y.log2) (i+16*offset) (i+16*offset+16*n) T (iter F (T-y.log2) y) (n*869922706427835735) := by
  obtain ⟨i,l,h,_,all⟩ := finite_progress nz live
  refine ⟨i,l,h,?_⟩
  intro offset n
  induction n with
  | zero => intro T _ _;rw [Nat.zero_mul];exact base _ _ _
  | succ n ih =>
    intro T late enough
    obtain ⟨d,Z,a,lo,hi,e,head,z,eq,p⟩ := all (offset+n) (by omega)
    rw [show i+16*(offset+n)=i+16*offset+16*n by omega] at eq p z
    subst Z
    rw [show i+16*offset+16*(n+1)=i+16*offset+16*n+16 by omega,
      show (n+1)*869922706427835735=n*869922706427835735+869922706427835735 from Nat.succ_mul _ _]
    have prev := ih T (by omega) enough
    have next := chunk (y:=y) (i:=i+16*offset+16*n) (T:=T) (by omega) lo hi e head z enough p (by omega)
    exact combine (u:=i+16*offset+16*n) (by omega) (by omega) prev next
end CountLift.Finite
