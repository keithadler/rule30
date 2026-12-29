import TenInterior
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier MixedClock
namespace CountLift.Header.TenFilm.Corner
open Spatial Barrier Interior.Code
set_option maxHeartbeats 2000000

/-- Cumulative duration of the intervening words, excluding the designated runs. -/
def between (f : Nat → List Nat) : Nat → Nat
  | 0 => 0
  | j+1 => between f j+(size (f j)-6)

theorem exactSize (xs : List Nat) (f : Nat → List Nat) (j : Nat) :
    size (stages xs f j)+10=size xs+10*2^j+between f j := by
  induction j with
  | zero => simp [stages,between]
  | succ j ih =>
    rw [stages,between,Nat.pow_succ]
    have a := concatSize (stages xs f j) (List.replicate (2^j) 0 ++ f j)
    have b := concatSize (List.replicate (2^j) 0) (f j)
    have c := sizeAge (selfRun (f j))
    rw [zeroSize] at b
    omega

theorem timing {X xs} (h : Shape X xs) : age X xs.length+6=size xs := by
  induction xs generalizing X with
  | nil => rfl
  | cons a xs ih =>
    have g : Shape (jump X) xs := fun i l => h (i+1) (by simpa using l)
    have k : departure X=6*a+6 := h 0 (by simp)
    rw [List.length_cons,Interior.Code.nextAge,k,size]
    have := ih g
    omega

theorem immediateFailure {X t n : Nat} (nz : X≠0) (wide : X.log2≤3*n) (big : 6≤n)
    (soon : 27*(X.log2+t)+222<350*n)
    (attempt : ∀ i, i<n → immediate (iter F t X) i) :
    ∃ i, i<n ∧ ¬Interior.valid (Spatial.orbit (iter F t X) i) := by
  apply Classical.byContradiction
  intro no
  have h := manyImmediate (Y:=iter F t X) (n:=n) (fun i l =>
    ⟨attempt i l,Classical.byContradiction (fun bad => no ⟨i,l,bad⟩)⟩)
  by_cases e : 20*((X.log2+t)/175)+20≤t
  · have := sharpSlope nz e h
    omega
  have := topBound nz h
  omega

/-- Only the attempted run itself needs to be checked. -/
theorem inBlock {X n : Nat} {xs : List Nat} (nz : X≠0)
    (wide : X.log2≤3*n) (big : 6≤n)
    (soon : 27*(X.log2+(size xs-6))+222<350*n)
    (h : Shape X (xs++List.replicate n 0)) :
    ∃ i, i<n ∧ ¬Interior.valid (Spatial.orbit X (xs.length+i)) := by
  have p : Shape X xs := by
    intro i l
    have g := h i (by simp;omega)
    rwa [List.getElem_append_left l] at g
  have a := timing p
  have q : ∀ i, i<n → immediate (iter F (age X xs.length) X) i := by
    intro i l
    unfold immediate
    rw [←evolve,← Interior.shift]
    have g := h (xs.length+i) (by simp [l])
    rw [List.getElem_append_right (by omega), List.getElem_replicate] at g
    exact g
  obtain ⟨i,l,bad⟩ := immediateFailure nz wide big (by omega) q
  exact ⟨i,l,by rwa [Interior.shift,evolve X xs.length]⟩

/-- A single cumulative deficit suffices, with no individual bound on any word. -/
theorem mixed {X j : Nat} {xs : List Nat} {f : Nat → List Nat}
    (nz : X≠0) (big : 6≤2^j)
    (deficit : 27*(X.log2+size xs+between f j)≤80*2^j)
    (h : Shape X (stages xs f j++List.replicate (2^j) 0)) :
    ∃ i, i<2^j ∧ ¬Interior.valid (Spatial.orbit X ((stages xs f j).length+i)) := by
  have := exactSize xs f j
  have := sizeAge (selfRun (stages xs f j))
  exact inBlock nz (by omega) big (by omega) h

/-- An unbounded additive deficit forces arbitrarily late failures.
The deficit can grow arbitrarily slowly, even on a sparse subsequence. -/
theorem unbounded {X : Nat} {xs : List Nat} {f : Nat → List Nat}
    (nz : X≠0) (deficit : ∀ D, ∃ j, 27*between f j+D≤80*2^j)
    (h : ∀ j, Shape X (stages xs f j++List.replicate (2^j) 0)) (N : Nat) :
    ∃ i, N≤i ∧ ¬Interior.valid (Spatial.orbit X i) := by
  obtain ⟨j,g⟩ := deficit (27*(X.log2+size xs)+80*(2*N+6))
  obtain ⟨i,_,bad⟩ := mixed nz (by omega) (by omega) (h j)
  refine ⟨_,?_,bad⟩
  cases j with
  | zero => simp at g;omega
  | succ j =>
    rw [Nat.pow_succ] at g
    rw [stages,List.length_append,List.length_append,List.length_replicate]
    omega

theorem excludes {X : Nat} {xs : List Nat} {f : Nat → List Nat}
    (nz : X≠0) (deficit : ∀ D, ∃ j, 27*between f j+D≤80*2^j)
    (h : ∀ j, Shape X (stages xs f j++List.replicate (2^j) 0)) :
    ¬∀ i, passes (Spatial.orbit X i) := by
  intro all
  obtain ⟨i,_,bad⟩ := unbounded nz deficit h 0
  exact bad ((Interior.exactTest _).mpr (all i))

#print axioms inBlock
#print axioms mixed
#print axioms unbounded
#print axioms excludes
end CountLift.Header.TenFilm.Corner
