import TenChanges
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier MixedClock
namespace CountLift.Header.TenFilm
open Spatial Barrier Interior.Code
set_option maxHeartbeats 3000000

def profile (xs : List Nat) := weight (code xs) (size xs-6)
def bursts (xs : List Nat) := (xs.filter (fun a => decide (0<a))).length

theorem trimCode {xs ys zs : List Nat} (same : code (xs++(ys++zs))=code xs) :
    code (xs++ys)=code xs := by
  have h := (stalled _ _).mp same
  rw [← List.append_assoc] at h
  exact (stalled _ _).mpr (trim h)

theorem afterPrefix (as bs : List Nat) (Y : Nat) (h : run Y (as++bs)) :
    run (Spatial.orbit Y as.length) bs := by
  induction as generalizing Y with
  | nil => exact h
  | cons a as ih => exact ih _ h.2.2

theorem zerosTen (m : Nat) (U : Nat) (h : run U (List.replicate m 0)) : Ten U (10*m) := by
  induction m generalizing U with
  | zero => intro i hi;omega
  | succ m ih =>
    rw [List.replicate_succ,run] at h
    have a : departure U=6 := h.1
    have b := ih _ h.2.2
    rw [jump,a] at b
    intro i hi
    by_cases l : i<10
    · exact tenBlock h.2.1 a i l
    have f := b (i-10) (by omega)
    rwa [reading,show 6+4+(i-10)=i by omega,show (i-10)%10=i%10 by omega] at f

theorem zeros {xs : List Nat} {n : Nat}
    (same : code (xs++List.replicate n 0)=code xs) :
    35*profile (xs++List.replicate n 0)≤62*profile xs := by
  let X := code xs
  let Z := Spatial.orbit X xs.length
  have ok := (stalled _ _).mp same
  have z : run Z (List.replicate n 0) := afterPrefix _ _ _ ok
  have a := zerosTen _ _ z
  unfold Z at a
  rw [evolve] at a
  have g := stretch (Interior.Code.start (selfRun xs)).2 a
  have length (ys : List Nat) : size (ys++List.replicate n 0)=size ys+10*n := by
    induction ys with
    | nil =>
      simp only [List.nil_append,size]
      suffices ∀ m, size (List.replicate m 0)=6+10*m from this n
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [List.replicate_succ,size,ih];omega
    | cons y ys ih => rw [List.cons_append,size,size,ih];omega
  unfold profile
  rw [same,length,sizeAge (selfRun xs),show age (code xs) xs.length+6+10*n-6=
    age (code xs) xs.length+10*n by omega,Nat.add_sub_cancel]
  exact g

theorem nextCost {xs : List Nat} {a : Nat} (same : code (xs++[a])=code xs) :
    15*profile (xs++[a])≤28*profile xs := by
  unfold profile
  rw [same,sizeAge ((stalled _ _).mp same),sizeAge (selfRun xs),Nat.add_sub_cancel,
    Nat.add_sub_cancel,List.length_append]
  exact oneJump (Interior.Code.start (selfRun xs)).2 _

theorem firstPositive (ys : List Nat) :
    (∃ n, ys=List.replicate n 0) ∨
    ∃ n a zs, ys=List.replicate n 0++(a+1)::zs := by
  induction ys with
  | nil => exact .inl ⟨0,rfl⟩
  | cons x xs ih =>
    cases x with
    | succ a => exact .inr ⟨0,a,xs,rfl⟩
    | zero =>
      rcases ih with ⟨n,rfl⟩|⟨n,a,zs,rfl⟩
      · exact .inl ⟨n+1,by rw [List.replicate_succ]⟩
      · exact .inr ⟨n+1,a,zs,by rw [List.replicate_succ,List.cons_append]⟩

theorem noBursts (n : Nat) : bursts (List.replicate n 0)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bursts,List.replicate_succ] at ih ⊢

theorem addBursts (xs ys : List Nat) : bursts (xs++ys)=bursts xs+bursts ys := by
  simp [bursts]

theorem relative {xs ys : List Nat} (same : code (xs++ys)=code xs) :
    75^bursts ys*(35*profile (xs++ys))≤248^bursts ys*(62*profile xs) := by
  induction hl : ys.length using Nat.strongRecOn generalizing ys xs with
  | ind l ih =>
    rcases firstPositive ys with ⟨n,rfl⟩|⟨n,a,zs,rfl⟩
    · rw [noBursts];simpa using zeros same
    let us := List.replicate n 0
    let vs := us++[a+1]
    have split : List.replicate n 0++(a+1)::zs=vs++zs := by simp [vs,us]
    rw [split] at same ⊢
    have e := trimCode same
    have f := trimCode (ys:=us) (zs:=[a+1]) e
    have g : code ((xs++us)++[a+1])=code (xs++us) := by
      rw [List.append_assoc,e,f]
    have cost : 75*profile (xs++vs)≤248*profile xs := by
      have h := nextCost g
      rw [List.append_assoc] at h
      have b := zeros f
      change 75*profile (xs++(List.replicate n 0++[a+1]))≤_
      unfold us at h
      omega
    have sub := ih zs.length (by simp at hl;omega) (ys:=zs) (xs:=xs++vs) (by rw [List.append_assoc,same,e]) rfl
    have one : bursts vs=1 := by rw [show vs=List.replicate n 0++[a+1] by rfl,addBursts,noBursts];simp [bursts]
    rw [addBursts,one,←List.append_assoc,Nat.pow_add,Nat.pow_one,Nat.pow_add,Nat.pow_one,
      Nat.mul_assoc,Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_left 75 sub) ?_
    rw [Nat.mul_left_comm 75,Nat.mul_left_comm 248,Nat.mul_left_comm 75 62,Nat.mul_left_comm 248 62]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cost)
#print axioms relative
end CountLift.Header.TenFilm
