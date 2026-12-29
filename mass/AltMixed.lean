import AltTable
import TenCumulative
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier MixedClock
namespace CountLift.Header.AltFilm
open Spatial Barrier Interior.Code TenFilm.Corner
set_option maxHeartbeats 2000000

def stages (xs : List Nat) (f : Nat → List Nat) : Nat → List Nat
  | 0 => xs
  | j+1 => stages xs f j ++ (List.replicate (2^j) 1 ++ f j)

theorem exactSize (xs : List Nat) (f : Nat → List Nat) (j : Nat) :
    size (stages xs f j)+16=size xs+16*2^j+between f j := by
  have ones (n : Nat) : size (List.replicate n 1)=6+16*n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,size,ih];omega
  induction j with
  | zero => simp [stages,between]
  | succ j ih =>
    rw [stages,between,Nat.pow_succ]
    have a := TenFilm.concatSize (stages xs f j) (List.replicate (2^j) 1 ++ f j)
    have b := TenFilm.concatSize (List.replicate (2^j) 1) (f j)
    rw [ones] at b
    have c := sizeAge (selfRun (f j))
    omega

theorem localMiss {X a n : Nat} (nz : X≠0) (wide : X.log2+64≤6*n)
    (early : 293*(X.log2+64+age X a)<5712*n)
    (shape : ∀ i, i<n → departure (Spatial.orbit X (a+i))=12) :
    ∃ i, i<n ∧ ¬Interior.valid (Spatial.orbit X (a+i)) := by
  apply Classical.byContradiction
  intro no
  have h := units (X:=Spatial.orbit X a) (n:=n) (by
    intro i l
    rw [← Interior.shift]
    exact ⟨shape i l,Classical.byContradiction (fun bad => no ⟨i,l,bad⟩)⟩)
  rw [evolve] at h
  have b := duration nz h
  unfold weight at b
  omega

theorem mixed {X j : Nat} {xs : List Nat} {f : Nat → List Nat}
    (nz : X≠0) (deficit : 293*(X.log2+64+size xs+between f j)≤1024*2^j)
    (h : TenFilm.Shape X (stages xs f j++List.replicate (2^j) 1)) :
    ∃ i, i<2^j ∧ ¬Interior.valid (Spatial.orbit X ((stages xs f j).length+i)) := by
  have p : TenFilm.Shape X (stages xs f j) := by
    intro i l
    have g := h i (by simp;omega)
    rwa [List.getElem_append_left l] at g
  have := timing p
  have := exactSize xs f j
  refine localMiss nz (by omega) (by omega) ?_
  intro i l
  have g := h ((stages xs f j).length+i) (by simp [l])
  rw [List.getElem_append_right (by omega),List.getElem_replicate] at g
  exact g

theorem unbounded {X : Nat} {xs : List Nat} {f : Nat → List Nat}
    (nz : X≠0) (deficit : ∀ D, ∃ j, 293*between f j+D≤1024*2^j)
    (h : ∀ j, TenFilm.Shape X (stages xs f j++List.replicate (2^j) 1)) (N : Nat) :
    ∃ i, N≤i ∧ ¬Interior.valid (Spatial.orbit X i) := by
  obtain ⟨j,g⟩ := deficit (293*(X.log2+64+size xs)+1024*(2*N+2))
  obtain ⟨i,_,bad⟩ := mixed nz (by omega) (h j)
  refine ⟨_,?_,bad⟩
  cases j with
  | zero => simp at g;omega
  | succ j =>
    rw [Nat.pow_succ] at g
    rw [stages,List.length_append,List.length_append,List.length_replicate]
    omega

theorem excludes {X : Nat} {xs : List Nat} {f : Nat → List Nat}
    (nz : X≠0) (often : ∀ M, ∃ j, M≤j ∧ 10*between f j≤34*2^j)
    (h : ∀ j, TenFilm.Shape X (stages xs f j++List.replicate (2^j) 1)) :
    ¬∀ i, passes (Spatial.orbit X i) := by
  have deficit : ∀ D, ∃ j, 293*between f j+D≤1024*2^j := by
    intro D
    obtain ⟨j,l,b⟩ := often D
    have : j<2^j := Nat.lt_two_pow_self
    exact ⟨j,by omega⟩
  intro all
  obtain ⟨i,_,bad⟩ := unbounded nz deficit h 0
  exact bad ((Interior.exactTest _).mpr (all i))

#print axioms localMiss
#print axioms mixed
#print axioms unbounded
#print axioms excludes
end CountLift.Header.AltFilm
