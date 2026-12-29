import TenBudget
namespace CountLift.Header.TenFilm
open Interior.Code
set_option maxHeartbeats 2000000

/-- Count maximal nonempty strings of consecutive zero digits. -/
def zeroRuns : List Nat → Nat
  | [] => 0
  | 0::xs => if xs.head?=some 0 then zeroRuns xs else zeroRuns xs+1
  | (_+1)::xs => zeroRuns xs

theorem strip (n : Nat) (xs : List Nat) (h : xs.head?≠some 0) :
    zeroRuns (List.replicate (n+1) 0++xs)=zeroRuns xs+1 := by
  induction n with
  | zero => simp [zeroRuns,h]
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,zeroRuns,ite_eq_left,ih]
    rw [List.replicate_succ,List.cons_append];rfl

theorem grouped {xs ys : List Nat} (same : code (xs++ys)=code xs) :
    35^zeroRuns ys*(15^bursts ys*profile (xs++ys)) ≤
    62^zeroRuns ys*(28^bursts ys*profile xs) := by
  induction hl : ys.length using Nat.strongRecOn generalizing ys xs with
  | ind l ih =>
    rcases firstPositive ys with ⟨n,rfl⟩|⟨n,a,zs,rfl⟩
    · rw [noBursts]
      cases n with
      | zero => simp [zeroRuns]
      | succ n =>
        have e := strip n [] (by simp)
        simp [zeroRuns] at e
        rw [e]
        simpa using zeros same
    let us := List.replicate n 0
    let vs := us++[a+1]
    have split : List.replicate n 0++(a+1)::zs=vs++zs := by simp [vs,us]
    rw [split] at same
    have e := trimCode same
    have f := trimCode (ys:=us) (zs:=[a+1]) e
    have g : code ((xs++us)++[a+1])=code (xs++us) := by rw [List.append_assoc,e,f]
    have j := nextCost g
    rw [List.append_assoc] at j
    have sub := ih zs.length (by simp at hl;omega) (ys:=zs) (xs:=xs++vs) (by rw [List.append_assoc,same,e]) rfl
    have count : bursts (List.replicate n 0++(a+1)::zs)=bursts zs+1 := by
      rw [addBursts,noBursts];simp [bursts]
    rw [count,split,← List.append_assoc,Nat.pow_succ,Nat.pow_succ]
    have mul := Nat.mul_le_mul_left 15 sub
    have step : 35^zeroRuns zs*((15^bursts zs*15)*profile (xs++vs++zs)) ≤
        62^zeroRuns zs*((28^bursts zs*28)*profile (xs++us)) := by
      refine Nat.le_trans (Nat.le_of_eq (by ac_rfl : _ = 15*(35^zeroRuns zs*(15^bursts zs*profile (xs++vs++zs))))) (Nat.le_trans mul ?_)
      rw [Nat.mul_left_comm 15,Nat.mul_left_comm 15, Nat.mul_assoc (28^_)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ j)
    rw [← split]
    cases n with
    | zero => simpa [zeroRuns,us] using step
    | succ n =>
      rw [strip n _ (by simp),zeroRuns,Nat.pow_succ,Nat.pow_succ]
      have b := zeros f
      rw [Nat.mul_comm _ 35,Nat.mul_assoc 35,Nat.mul_comm _ 62,Nat.mul_assoc 62]
      refine Nat.le_trans (Nat.mul_le_mul_left 35 step) ?_
      rw [Nat.mul_left_comm 35,Nat.mul_left_comm 35,Nat.mul_left_comm 62 (62^_),Nat.mul_left_comm 62 (28^_*28)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ b)

/-- A duration beyond the grouped budget forces at least one new seed bit. -/
theorem overrun {xs ys : List Nat}
    (long : 62^zeroRuns ys*(28^bursts ys*profile xs) <
      35^zeroRuns ys*(15^bursts ys*weight (code xs) (size (xs++ys)-6))) :
    code xs+2^size xs≤code (xs++ys) := by
  apply cost
  intro eq
  have h := grouped eq
  unfold profile at h long
  rw [eq] at h
  exact Nat.not_lt_of_ge h long

#print axioms grouped
#print axioms overrun
end CountLift.Header.TenFilm
