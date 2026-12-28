import BasinCap
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint FiniteTransfer MixedClock
namespace CountLift.Basin
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem retreat {x y D E : Nat} (a : Immortal x) (b : Immortal y)
    (l : 5≤D) (u : 5≤E) (e : iter F D x=iter F E y)
    (z : Immortal (iter F E y)) :
    iter F (D-5) x=iter F (E-5) y := by
  have h : (iter F E y).testBit 0=false := startZero (by decide) (z 1)
  apply (iter_F_and_trace_injective_on_seeds.2 5 _ _).mp
  refine ⟨?_,(backFive l (a _) e h).trans (backFive u (b _) rfl h).symm⟩
  rw [← iter_F_add,← iter_F_add,Nat.sub_add_cancel l,Nat.sub_add_cancel u,e]

theorem advance {y i d h T : Nat} (live : Immortal y) (wide : y.log2+99≤i)
    (lo : 132≤d) (hi : d≤140) (even : d%2=0) (head : h∈reps)
    (z : Immortal (iter F (i+332+d-y.log2) y))
    (lift : Lift i h (332+d) (iter F (i+332+d-y.log2) y)) (late : i+327+d≤T) :
    Many i (i+16) T (iter F (T-y.log2) y) 869922706427835735 := by
  rw [← quota8]
  suffices aux : ∀ j, j≤8 → Many i (i+2*j) T (iter F (T-y.log2) y) (quota j) from
    aux 8 (by decide)
  intro j
  induction j with
  | zero => intro _;exact empty _ _ _
  | succ j ih =>
    intro small
    rw [quota]
    apply plus (u:=i+2*j) (by omega) (by omega) (ih (by omega))
    obtain ⟨a,ha,p⟩ := shorten (by omega) head lift (r:=2*j) (by omega) (by omega)
    obtain ⟨xs,nd,len,ok⟩ := permanent (by omega) ha p z
    refine ⟨_,compare (j:=j) (by omega) lo hi even,xs,nd,len,?_⟩
    intro x hx
    obtain ⟨sz,_,eq,imm⟩ := ok x hx
    refine ⟨by omega,by omega,?_,imm⟩
    have merge := retreat imm live (by omega) (by omega) eq z
    rw [show T-x.log2=(332+d-2*j-5)+(T-(i+327+d)) by omega,iter_F_add,merge,
      ← iter_F_add,show i+332+d-y.log2-5+(T-(i+327+d))=T-y.log2 by omega]

theorem cascade451 {y : Nat} (live : Immortal y) :
    ∃ i, y.log2+24798≤i ∧ i≤y.log2+24812 ∧ ∀ offset n T, i+16*offset+16*n+451≤T →
      Many (i+16*offset) (i+16*offset+16*n) T (iter F (T-y.log2) y) (n*869922706427835735) := by
  obtain ⟨i,l,h,_,all⟩ := progress live
  refine ⟨i,l,h,?_⟩
  intro offset n
  induction n with
  | zero => intro T _;rw [Nat.zero_mul];exact empty _ _ _
  | succ n ih =>
    intro T late
    obtain ⟨d,Z,a,lo,hi,e,head,z,eq,p⟩ := all (offset+n)
    rw [show i+16*(offset+n)=i+16*offset+16*n by omega] at eq p
    subst Z
    rw [show i+16*offset+16*(n+1)=i+16*offset+16*n+16 by omega,
      show (n+1)*869922706427835735=n*869922706427835735+869922706427835735 from Nat.succ_mul _ _]
    have prev := ih T (by omega)
    have next := advance (y:=y) (i:=i+16*offset+16*n) (T:=T) live (by omega) lo hi e head z p (by omega)
    exact plus (u:=i+16*offset+16*n) (by omega) (by omega) prev next
#print axioms cascade451
end CountLift.Basin
