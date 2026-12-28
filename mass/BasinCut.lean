import VariableCap
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint FiniteTransfer
namespace CountLift
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

theorem partition_at {P : Nat → Prop} {m : Nat} (rows : Batch P m) (u : Nat) :
    ∃ a b, m=a+b ∧ Batch (fun x => P x ∧ x.log2<u) a ∧ Batch (fun x => P x ∧ u≤x.log2) b := by
  obtain ⟨xs,nd,rfl,p⟩ := rows
  let f := fun z : Nat => decide (z.log2<u)
  let g := fun z : Nat => decide (u≤z.log2)
  refine ⟨(xs.filter f).length,(xs.filter g).length,?_,
    ⟨xs.filter f,nd.filter _,rfl,?_⟩,xs.filter g,nd.filter _,rfl,?_⟩
  · clear nd p
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases h : x.log2<u
      · simp [f,g,h,Nat.not_le.mpr h] at *;omega
      · simp [f,g,h,Nat.le_of_not_gt h] at *;omega
  · intro z h
    obtain ⟨a,b⟩ := List.mem_filter.mp h
    exact ⟨p z a,of_decide_eq_true b⟩
  intro z h
  obtain ⟨a,b⟩ := List.mem_filter.mp h
  exact ⟨p z a,of_decide_eq_true b⟩

def Early (k n H Z r x : Nat) := Arrives k n H Z x ∧ x.log2<k+16*n-16*r

theorem residual {k n H Z m r : Nat} (time : 20≤H)
    (batch : Batch (Arrives k n H Z) m) :
    ∃ a, Batch (Early k n H Z r) a ∧ m≤a+capacity (240+8*r) := by
  obtain ⟨a,b,eq,p,xs,nd,len,law⟩ := partition_at batch (k+16*n-16*r)
  have cap := recent (k:=k) (n:=n) (Z:=Z) (r:=r) (m:=b) time
    ⟨xs,nd,len,fun x hx => ⟨(law x hx).1,by have := (law x hx).2;omega⟩⟩
  exact ⟨a,p,by omega⟩

theorem strict_tail {k n H Z m r : Nat} (time : 20≤H) (long : 6*5^r≤n)
    (batch : Batch (fun x => Arrives k n H Z x ∧ k+16*n≤x.log2+16*r) m) :
    m<n*869922706427835735 := by
  have h := recent time batch
  have c := trailing_cap r
  omega

theorem saving_of_early {k n H r : Nat} (time : 20≤H)
    (bound : ∀ Z a, Batch (Early k n H Z r) a →
      a+capacity (240+8*r)<n*869922706427835735) : Saving k n H := by
  intro Z m rows
  obtain ⟨a,h,c⟩ := residual (r:=r) time rows
  exact Nat.lt_of_le_of_lt c (bound Z a h)
end CountLift
