import WhiteBound
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
namespace DiagonalLedger

theorem million {X : Nat} (res : X%65536=33110) (size : X<2^36) :
    ∃ j, 0<j ∧ j≤54 ∧ white (iter F j X)=true := by
  apply treeSound (n:=20) (t:=6) (by decide) (by decide) size
  change tree 54 20 6 (X%65536)=true
  rw [res];exact verified

theorem sharp54 : hit (F 64904724822) 53=false ∧ white (iter F 54 64904724822)=true ∧
    64904724822%65536=33110 ∧ 64904724822<2^36 := by decide +kernel

theorem gap36 {X : Nat} (res : X%65536=33110) (size : X%2^64<2^36) :
    ∃ j, 0<j ∧ j≤54 ∧ white (iter F j X)=true := by
  have low : X%2^64%65536=33110 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 65536 ∣ 2^64)];exact res
  obtain ⟨j,l,h,p⟩ := million low size
  refine ⟨j,l,h,?_⟩
  rw [whiteLocal] at p ⊢
  rwa [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega : 10+j≤64))] at p

theorem viaGap36 (test : ∀ X : Nat, X%65536=33110 → 2^20≤X%2^47 →
    2^36≤X%2^64 → ∃ j, 0<j ∧ white (iter F j X)=true) : MassDiverges := by
  apply viaTen
  intro X r a
  by_cases b : X%2^64<2^36
  · obtain ⟨j,h,_,p⟩ := gap36 r b
    exact ⟨j,h,p⟩
  exact test X r a (by omega)

#print axioms gap36
#print axioms sharp54
#print axioms viaGap36
end DiagonalLedger
