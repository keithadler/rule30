import InteriorLimit
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
namespace CountLift.Header.Interior.Code

/-- The search needs only the original seed. Check the proposed trace directly. -/
def continues (X : Nat) : Nat → List Nat → Bool
  | 0, _ => true
  | n+1, xs => (List.range ((26*size xs+24)/90+1)).any fun a =>
      let next := xs++[a]
      (trace X (size next)==word next) && continues X n next

theorem iff_extension (xs : List Nat) (n : Nat) :
    continues (code xs) n xs=true ↔
    ∃ ys : List Nat, ys.length=n ∧ code (xs++ys)=code xs := by
  induction n generalizing xs with
  | zero => exact ⟨fun _ => ⟨[],rfl,by simp⟩,fun _ => rfl⟩
  | succ n ih =>
    rw [continues,List.any_eq_true]
    simp only [Bool.and_eq_true,beq_iff_eq,← decode,← stalled,List.mem_range]
    constructor
    · rintro ⟨a,_,h,c⟩
      rw [← h] at c
      obtain ⟨ys,l,e⟩ := (ih _).mp c
      exact ⟨a::ys,by simp [l],by simpa using e.trans h⟩
    rintro ⟨ys,l,e⟩
    cases ys with
    | nil => simp at l
    | cons a ys =>
      have t : run (code xs) ((xs++[a])++ys) := by simpa using (stalled _ _).mp e
      have h := (stalled xs [a]).mpr (trim t)
      refine ⟨a,by have := digit h;omega,h,?_⟩
      rw [← h]
      exact (ih _).mpr ⟨ys,by simpa using l,by simpa using e.trans h.symm⟩

theorem stop_iff : MassDiverges ↔ ∀ xs, ∃ n, continues (code xs) n xs=false := by
  rw [escape_iff]
  constructor
  · intro esc xs
    obtain ⟨n,b⟩ := esc xs
    refine ⟨n,?_⟩
    apply Bool.eq_false_iff.mpr
    intro ok
    obtain ⟨ys,l,h⟩ := (iff_extension xs n).mp ok
    have := b ys l
    have := Nat.two_pow_pos (size xs)
    omega
  intro stop xs
  obtain ⟨n,no⟩ := stop xs
  refine ⟨n,fun ys l => cost xs ys ?_⟩
  intro eq
  have := (iff_extension xs n).mpr ⟨ys,l,eq⟩
  simp [no] at this

#print axioms stop_iff
end CountLift.Header.Interior.Code

namespace CountLift.Header.Interior.Code
set_option maxRecDepth 8000
set_option maxHeartbeats 6000000

theorem oneMore :
    continues (code [4,2,3,0]) 1 [4,2,3,0]=true ∧
    continues (code [4,2,3,0]) 2 [4,2,3,0]=false := by
  refine ⟨(iff_extension _ _).mpr ⟨[0],rfl,example100⟩,?_⟩
  have ok : run 1184007798395653221008808964374 [4,2,3,0] := by
    rw [decode];decide +kernel
  rw [← (cylinder _ _).mp ok]
  decide +kernel
#print axioms oneMore
end CountLift.Header.Interior.Code
