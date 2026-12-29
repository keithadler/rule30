import TenBudget
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier MixedClock
namespace CountLift.Header.TenFilm
open Spatial Barrier Interior.Code
set_option maxHeartbeats 2000000

theorem duration (xs ys : List Nat) :
    size xs+10*ys.length≤size (xs++ys) := by
  induction xs with
  | nil =>
    simp only [List.nil_append,size]
    induction ys with
    | nil => exact Nat.le_refl _
    | cons a ys ih => rw [size,List.length_cons];omega
  | cons a xs ih => rw [size,List.cons_append,size];omega

def room (xs : List Nat) := (code xs).log2+176+(size xs-6)
def cap (xs : List Nat) (m : Nat) :=
  ((248^m*(62*profile xs))/(75^m*35)-room xs)/10

theorem bounded {xs ys : List Nat} (same : code (xs++ys)=code xs) :
    ys.length≤cap xs (bursts ys) := by
  have a := relative same
  rw [←Nat.mul_assoc,Nat.mul_comm (75^_ * 35)] at a
  have b := (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.pow_pos (by decide : 0<75)) (by decide : 0<35))).mpr a
  have c := duration xs ys
  have l := sizeAge (selfRun xs)
  unfold profile weight at b
  rw [same] at b
  unfold cap room profile weight
  omega

theorem takeBursts {m : Nat} (ys : List Nat) (le : m≤bursts ys) :
    ∃ as bs, ys=as++bs ∧ bursts as=m := by
  induction ys generalizing m with
  | nil => exact ⟨[],[],rfl,by have : bursts []=0 := rfl;omega⟩
  | cons a ys ih =>
    by_cases z : m=0
    · exact ⟨[],a::ys,rfl,z.symm⟩
    have eq : bursts (a::ys)=bursts [a]+bursts ys := addBursts [a] ys
    have small : bursts [a]≤1 := List.length_filter_le _ _
    obtain ⟨u,v,e,h⟩ := ih (m:=m-bursts [a]) (by omega)
    refine ⟨[a]++u,v,by simp [e],?_⟩
    rw [addBursts,h];omega

theorem burst_iff : MassDiverges ↔ ∀ xs, ∃ m, ∀ ys, bursts ys=m →
    code xs+2^size xs≤code (xs++ys) := by
  rw [escape_iff]
  constructor
  · intro esc xs
    obtain ⟨n,h⟩ := esc xs
    refine ⟨n,fun ys len => cost xs ys ?_⟩
    intro e
    have l : n≤ys.length := len ▸ List.length_filter_le _ _
    have eq := trimCode (ys:=ys.take n) (zs:=ys.drop n) (by simpa using e : code (xs++(ys.take n++ys.drop n))=code xs)
    have a := h (ys.take n) (by simp [l])
    have := Nat.two_pow_pos (size xs)
    omega
  intro esc xs
  obtain ⟨m,h⟩ := esc xs
  have finite (j : Nat) : ∃ B, ∀ k, k<j → cap xs k≤B := by
    induction j with
    | zero => exact ⟨0,by intro k hk;omega⟩
    | succ j ih =>
      obtain ⟨b,e⟩ := ih
      refine ⟨max b (cap xs j),?_⟩
      intro k l
      by_cases kj : k=j
      · rw [kj];omega
      have := e k (by omega)
      omega
  obtain ⟨B,large⟩ := finite m
  refine ⟨B+1,?_⟩
  intro ys len
  apply Interior.Code.cost
  intro eq
  by_cases b : m≤bursts ys
  · obtain ⟨u,v,rfl,hu⟩ := takeBursts ys b
    have a := h u hu
    have l := trimCode eq
    have := Nat.two_pow_pos (size xs)
    omega
  have a := bounded eq
  have := large _ (Nat.lt_of_not_ge b)
  omega
#print axioms bounded
#print axioms burst_iff
end CountLift.Header.TenFilm
