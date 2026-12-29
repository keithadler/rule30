import BurstWalk
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier MixedClock
namespace CountLift.Header.TenFilm
open Spatial Barrier Interior.Code
set_option maxHeartbeats 3000000

/-- Too many immediate tens relative to the entire earlier history. -/
theorem longRun {X n : Nat} {xs : List Nat}
    (wide : 2*X.log2+200≤n) (soon : size xs≤12*n+6) :
    ¬run X (xs++List.replicate n 0) := by
  intro ok
  have pre := trim ok
  have h := zerosTen _ _ (afterPrefix _ _ _ ok)
  rw [evolve] at h
  have a := stretch (Interior.Code.start pre).2 h
  have b := sizeAge pre
  unfold weight at a
  omega

def stages (xs : List Nat) (f : Nat → List Nat) : Nat → List Nat
  | 0 => xs
  | j+1 => stages xs f j ++ (List.replicate (2^j) 0 ++ f j)

theorem concatSize (xs ys : List Nat) : size (xs++ys)+6=size xs+size ys := by
  induction xs with
  | nil => simp [size,Nat.add_comm]
  | cons a xs ih => rw [List.cons_append,size,size];omega

theorem zeroSize (n : Nat) : size (List.replicate n 0)=6+10*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,size,ih];omega

theorem stageBound (xs : List Nat) {f : Nat → List Nat} (small : ∀ i, size (f i)≤166) (j : Nat) :
    size (stages xs f j)+10≤size xs+10*2^j+160*j := by
  induction j with
  | zero => simp [stages]
  | succ j ih =>
    rw [stages,Nat.pow_succ]
    have a := concatSize (stages xs f j) (List.replicate (2^j) 0 ++ f j)
    have b := concatSize (List.replicate (2^j) 0) (f j)
    rw [zeroSize] at b
    have := small j
    omega

theorem exp (j : Nat) (late : 11≤j) : 160*j≤2^j := by
  induction j with
  | zero => omega
  | succ i ih =>
    by_cases h : i=10
    · subst i;decide
    have := ih (by omega)
    rw [Nat.pow_succ];omega

theorem doubling {X j : Nat} {xs : List Nat} {f : Nat → List Nat}
    (small : ∀ i, size (f i)≤166) (late : 11≤j)
    (wide : 2*X.log2+200≤2^j) (past : size xs≤2^j) :
    ¬run X (stages xs f (j+1)) := by
  intro ok
  rw [stages,← List.append_assoc] at ok
  have := stageBound xs small j
  have := exp j late
  exact longRun wide (by omega) (trim ok)

theorem noInfinite (X : Nat) (xs : List Nat) {f : Nat → List Nat}
    (small : ∀ i, size (f i)≤166) : ¬∀ j, run X (stages xs f j) := by
  intro all
  let j := 2*X.log2+200+size xs
  have h : j<2^j := Nat.lt_two_pow_self
  exact doubling small (j:=j) (by omega) (by omega) (by omega) (all _)

theorem frequent (xs : List Nat) {f : Nat → List Nat} (small : ∀ i, size (f i)≤166)
    {j : Nat} (late : 11≤j) (past : size xs≤2^j) :
    size (stages xs f j)≤12*((stages xs f j).length+1) := by
  have count (i : Nat) : 2^i≤(stages xs f i).length+1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [stages,List.length_append,List.length_append,List.length_replicate,Nat.pow_succ]
      omega
  have := count j
  have := stageBound xs small j
  have := exp j late
  omega

theorem largeCode (xs : List Nat) {f : Nat → List Nat}
    (small : ∀ i, size (f i)≤166) {j : Nat} (late : 11≤j) (past : size xs≤2^j) :
    2^j<2*(code (stages xs f (j+1))).log2+200 := by
  exact Nat.lt_of_not_ge (fun h => doubling small late h past (selfRun _))

#print axioms longRun
#print axioms doubling
#print axioms noInfinite
#print axioms frequent
#print axioms largeCode
end CountLift.Header.TenFilm
