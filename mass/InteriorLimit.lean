import InteriorGrowth
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier Repeat84 MixedClock
namespace CountLift.Header.Interior.Code
open Spatial Barrier
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- Staying at the same seed imposes an upper bound on the next digit. -/
theorem digit {xs : List Nat} {a : Nat} (h : code (xs++[a])=code xs) :
    90*a ≤ 26*size xs+24 := by
  have ok := (stalled _ _).mp h
  have k := (branch ok xs.length (by simp)).2
  simp at k
  rw [evolve] at k
  have nz := (start (selfRun xs)).2
  have l := (Nat.log2_lt nz).mpr (small xs)
  have e := sizeAge (selfRun xs)
  by_cases p : (code xs).log2<14*age (code xs) xs.length
  · have := Pullback.slope nz p
    omega
  have := Pullback.rawEarly (Y:=code xs) (t:=age (code xs) xs.length) (by omega)
  omega

def candidates (xs : List Nat) :=
  (List.range ((26*size xs+24)/90+1)).filter (fun a => code (xs++[a])==code xs)

theorem listed (xs : List Nat) (a : Nat) : a∈candidates xs ↔ code (xs++[a])=code xs := by
  simp only [candidates,List.mem_filter,List.mem_range,beq_iff_eq]
  exact ⟨And.right,fun e => ⟨by have := digit e;omega,e⟩⟩

theorem singleton {xs : List Nat} {a b : Nat} (p : a∈candidates xs) (q : b∈candidates xs) : a=b := by
  simpa using onlyOne (ys:=[a]) (zs:=[b]) rfl ((listed _ _).mp p) ((listed _ _).mp q)

theorem example100 : code ([4,2,3,0]++[0])=code [4,2,3,0] := by
  have ok : run 1184007798395653221008808964374 ([4,2,3,0]++[0]) := by
    rw [decode]
    decide +kernel
  have a := (cylinder _ _).mp ok
  have b := (cylinder _ _).mp (trim ok)
  rw [← a,← b]
  decide +kernel

#print axioms digit
#print axioms singleton
#print axioms example100
end CountLift.Header.Interior.Code
