import OrbitScreen
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Frame80 MixedClock Adjacent
namespace ResetCount
abbrev Word := List Bool

def words (n : Nat) : List Word :=
  if n=0 then [[]] else
  (if 6≤n then (words (n-6)).map (block6 ++ ·) else []) ++
  (if 10≤n then (words (n-10)).map (block10 ++ ·) else [])
termination_by n
decreasing_by all_goals omega

theorem sound {n : Nat} {w : Word} (mem : w∈words n) : Blocks w ∧ w.length=n := by
  induction n using Nat.strongRecOn generalizing w with
  | ind n ih =>
    rw [words] at mem
    split at mem
    · simp at mem; subst w; exact ⟨.empty,by simp_all⟩
    rcases List.mem_append.mp mem with h|h
    · split at h
      · obtain ⟨v,m,rfl⟩ := List.mem_map.mp h
        obtain ⟨a,b⟩ := ih _ (by omega) m
        exact ⟨.six a,by rw [List.length_append,b,show block6.length=6 by rfl]; omega⟩
      contradiction
    split at h
    · obtain ⟨v,m,rfl⟩ := List.mem_map.mp h
      obtain ⟨a,b⟩ := ih _ (by omega) m
      exact ⟨.ten a,by rw [List.length_append,b,show block10.length=10 by rfl]; omega⟩
    contradiction

theorem complete {w : Word} (h : Blocks w) : w∈words w.length := by
  induction h with
  | empty => rw [words]; simp
  | @six w _ ih =>
    rw [List.length_append,show block6.length=6 by rfl,words,ite_eq_right (by omega)]
    exact List.mem_append.mpr (.inl (by rw [ite_eq_left (by omega),Nat.add_sub_cancel_left]; exact List.mem_map.mpr ⟨w,ih,rfl⟩))
  | @ten w _ ih =>
    rw [List.length_append,show block10.length=10 by rfl,words,ite_eq_right (by omega)]
    exact List.mem_append.mpr (.inr (by rw [ite_eq_left (by omega),Nat.add_sub_cancel_left]; exact List.mem_map.mpr ⟨w,ih,rfl⟩))

private theorem prepend {ws : List Word} (p : Word) (h : ws.Nodup) :
    (ws.map (p ++ ·)).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  exact List.Pairwise.imp (fun ne e => ne (List.append_cancel_left e)) h

theorem unique (n : Nat) : (words n).Nodup := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [words]
    split
    · simp
    refine List.nodup_append.mpr ⟨?_,?_,?_⟩
    · split
      · exact prepend _ (ih _ (by omega))
      simp
    · split
      · exact prepend _ (ih _ (by omega))
      simp
    intro x hx y hy
    split at hx <;> try contradiction
    split at hy <;> try contradiction
    obtain ⟨u,m,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    have := (sound m).1
    cases this <;> simp [block6,block10]

def tally (n : Nat) := (words n).length

theorem recurrence (n : Nat) : tally n = if n=0 then 1 else
    (if 6≤n then tally (n-6) else 0)+(if 10≤n then tally (n-10) else 0) := by
  unfold tally
  rw [words]
  split
  · rfl
  rw [List.length_append]
  split <;> split <;> simp
private def table : Array Nat := #[1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 2, 0, 1, 0, 1, 0, 3, 0, 1, 0, 3, 0, 4, 0, 2, 0, 6, 0, 5, 0, 5, 0, 10, 0, 7, 0, 11, 0, 15, 0, 12, 0, 21, 0, 22, 0, 23, 0, 36, 0, 34, 0, 44, 0, 58, 0, 57, 0, 80, 0, 92, 0, 101, 0, 138, 0, 149, 0, 181, 0, 230, 0, 250, 0, 319, 0, 379, 0, 431, 0, 549, 0, 629, 0, 750, 0, 928, 0, 1060, 0, 1299, 0, 1557, 0, 1810, 0, 2227, 0, 2617, 0, 3109, 0, 3784, 0, 4427, 0, 5336, 0, 6401, 0, 7536, 0, 9120, 0, 10828, 0, 12872, 0, 15521, 0, 18364, 0, 21992, 0, 26349, 0, 31236, 0, 37513, 0, 44713, 0, 53228, 0, 63862, 0, 75949, 0, 90741, 0, 108575, 0, 129177, 0, 154603, 0, 184524, 0, 219918, 0, 263178, 0, 313701, 0, 374521, 0, 447702, 0, 533619, 0, 637699, 0, 761403, 0, 908140, 0, 1085401, 0, 1295022, 0, 1545839, 0, 1846804, 0, 2203162, 0, 2631240, 0, 3141826, 0, 3749001, 0, 4478044, 0, 5344988, 0, 6380241, 0, 7619870, 0, 9093989, 0, 10858285, 0, 12964858, 0, 15474230, 0, 18478155, 0, 22058847, 0, 26332515, 0, 31443013, 0, 37533077, 0, 44810670, 0, 53501860, 0, 63865592, 0, 76253683, 0, 91034937, 0, 108676262, 0, 129755543, 0, 154900529, 0, 184929945, 0, 220790480, 0, 263576791, 0, 314685488, 0, 375691009, 0, 448506736, 0, 535475968, 0, 639267800, 0, 763192224, 0, 911166977, 0, 1087774536, 0, 1298668192, 0, 1550434777, 0, 1850966760, 0, 2209835169, 0, 2638209313, 0, 3149634952, 0, 3760269946, 0, 4489176073, 0, 5359470121, 0, 6398479259, 0, 7638811025, 0, 9119740067, 0, 10887655332, 0, 12998281146, 0, 15518219326, 0, 18526466357, 0, 22118021213, 0, 26405874658, 0, 31524747503, 0, 37636240539, 0, 44932341015, 0, 53642768716, 0, 64042115197, 0, 76457088518, 0, 91279009255, 0, 108974456212, 0, 130099857234, 0, 155321124452, 0, 185431544730, 0, 221378866489, 0, 264295580664, 0, 315531401964, 0, 376699990941]
private def val (n : Nat) := table[n]?.getD 0
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
theorem counts (n : Nat) (le : n≤316) : tally n=val n := by
  have check : (List.range 317).all (fun j => decide (val j =
      if j=0 then 1 else (if 6≤j then val (j-6) else 0)+(if 10≤j then val (j-10) else 0)))=true := by
    decide +kernel
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [recurrence,of_decide_eq_true (List.all_eq_true.mp check n (List.mem_range.mpr (by omega)))]
    split
    · rfl
    rw [ih (n-6) (by omega) (by omega),ih (n-10) (by omega) (by omega)]

theorem minimum {D : Nat} (lo : 150≤D) (hi : D≤158) (even : D%2=0) :
    154603≤tally D ∧ 75949≤tally (D-8) ∧ 37513≤tally (D-16) ∧ 18364≤tally (D-24) ∧
    230≤tally (D-74) ∧ 101≤tally (D-82) ∧ 57≤tally (D-90) ∧ 23≤tally (D-98) := by
  repeat rw [counts _ (by omega)]
  rcases (show D=150 ∨ D=152 ∨ D=154 ∨ D=156 ∨ D=158 by omega) with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem total {d : Nat} (l : 150≤d) (h : d≤158) (e : d%2=0) :
    185431544730≤tally (158+d) ∧ tally 158=313701 ∧
    48499115703≤tally d * tally 158 := by
  rw [counts _ (by omega),counts 158 (by decide),counts d (by omega)]
  rcases (show d=150 ∨ d=152 ∨ d=154 ∨ d=156 ∨ d=158 by omega) with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
#print axioms total
#print axioms minimum
end ResetCount
