import TenCorner
import InteriorRuns
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier MixedClock
namespace CountLift.Header.TenFilm.Corner
open Spatial Barrier Interior.Code
set_option maxHeartbeats 2000000

def measure (B Y t : Nat) := max (2*(Y.log2+B)) (Y.log2+B+t)
abbrev scale := measure 20
def base (xs : List Nat) := scale (code xs) (size xs-6)

theorem topBound {Y t k : Nat} (nz : Y≠0) (h : Ten (iter F t Y) k) :
    k≤Y.log2+t+7 := by
  have cert : ∀ d : Fin 155, (List.range 7).any (fun j => cell (1+d.val+j) 0)=true := by
    decide +kernel
  let d := Y.log2+t
  obtain ⟨j,l,g⟩ := List.any_eq_true.mp (cert ⟨d%155,by omega⟩)
  rw [List.mem_range] at l
  have live : cell (1+(d+j)) 0=true := by
    unfold cell Rule30NineTenthsRing.column at g ⊢
    change cell (1+d%155+j) 0=true at g
    rw [show 1+(d+j)=d+(1+j) by omega,Nat.add_mod]
    unfold cell Rule30NineTenthsRing.column at g
    rw [show 1+d%155+j=d%155+(1+j) by omega,Nat.add_mod,Nat.mod_mod] at g
    exact g
  apply Nat.le_of_not_gt
  intro bad
  have f := rewind h 0 (by omega) (d+j) (by unfold d;omega)
  simp only [Nat.mul_zero,Nat.sub_zero] at f
  have top := (Rule30PeriodTwoWidth13.iter_top Y nz t).1
  rw [live,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le top
    (Nat.pow_le_pow_right (by decide) (by unfold d;omega)))] at f
  exact Bool.false_ne_true f

/-- A 20-bit offset suffices for the product estimate. -/
theorem tenCost {Y t k : Nat} (nz : Y≠0) (h : Ten (iter F t Y) k) :
    35*scale Y (t+k) ≤ 62*scale Y t := by
  unfold scale measure
  by_cases l : 20*((Y.log2+t)/175)+20≤t
  · have := sharpSlope nz l h
    omega
  have short := topBound nz h
  have bound : 70*t≤54*Y.log2+1535 := by
    by_cases hi : Y.log2+t<175
    · have z : (Y.log2+t)/175=0 := Nat.div_eq_of_lt hi
      omega
    omega
  omega

theorem anyJump {Y : Nat} (nz : Y≠0) (n : Nat) :
    15*scale Y (age Y (n+1)) ≤ 28*scale Y (age Y n) := by
  unfold scale measure
  rw [age,evolve]
  by_cases early : 14*age Y n≤Y.log2
  · have := Pullback.rawEarly early
    omega
  have := Pullback.slope (t:=age Y n) nz (by omega)
  omega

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
    35*base (xs++List.replicate n 0)≤62*base xs := by
  let X := code xs
  let Z := Spatial.orbit X xs.length
  have ok := (stalled _ _).mp same
  have z : run Z (List.replicate n 0) := afterPrefix _ _ _ ok
  have a := zerosTen _ _ z
  unfold Z at a
  rw [evolve] at a
  have g := tenCost (Interior.Code.start (selfRun xs)).2 a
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
  unfold base
  rw [same,length,sizeAge (selfRun xs),show age (code xs) xs.length+6+10*n-6=
    age (code xs) xs.length+10*n by omega,Nat.add_sub_cancel]
  unfold X at g
  unfold scale measure at g ⊢
  omega

theorem nextCost {xs : List Nat} {a : Nat} (same : code (xs++[a])=code xs) :
    15*base (xs++[a])≤28*base xs := by
  unfold base
  rw [same,sizeAge ((stalled _ _).mp same),sizeAge (selfRun xs),Nat.add_sub_cancel,
    Nat.add_sub_cancel,List.length_append]
  exact anyJump (Interior.Code.start (selfRun xs)).2 _

theorem grouped {xs ys : List Nat} (same : code (xs++ys)=code xs) :
    35^zeroRuns ys*(15^bursts ys*base (xs++ys)) ≤
    62^zeroRuns ys*(28^bursts ys*base xs) := by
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
    have step : 35^zeroRuns zs*((15^bursts zs*15)*base (xs++vs++zs)) ≤
        62^zeroRuns zs*((28^bursts zs*28)*base (xs++us)) := by
      refine Nat.le_trans (Nat.le_of_eq (by ac_rfl : _ = 15*(35^zeroRuns zs*(15^bursts zs*base (xs++vs++zs))))) (Nat.le_trans mul ?_)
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
    (long : 62^zeroRuns ys*(28^bursts ys*base xs) <
      35^zeroRuns ys*(15^bursts ys*scale (code xs) (size (xs++ys)-6))) :
    code xs+2^size xs≤code (xs++ys) := by
  apply Interior.Code.cost
  intro eq
  have h := grouped eq
  unfold base at h long
  rw [eq] at h
  exact Nat.not_lt_of_ge h long

#print axioms tenCost
#print axioms grouped
#print axioms overrun
end CountLift.Header.TenFilm.Corner
