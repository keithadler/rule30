import WaveDeadline
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Endpoint Repeat84 MixedClock
namespace CountLift.Header.Pullback
open Spatial Barrier
set_option maxHeartbeats 3000000

theorem rawEarly {Y t : Nat} (lo : 14*t≤Y.log2) :
    t+departure (iter F t Y)≤Y.log2+16 := by
  have a := rewind (k:=departure (iter F t Y)) (initial _) t (Nat.le_refl t)
  rw [Nat.sub_self,iter] at a
  let d := Y.log2-14*t
  have test : ∀ i : Fin 84, (List.range 16).any (fun j => w (i.val+j))=true := by decide +kernel
  obtain ⟨j,l,h⟩ := List.any_eq_true.mp (test ⟨d%84,by omega⟩)
  rw [List.mem_range] at l
  have eq : w (d+j)=true := by simpa [w,Nat.add_assoc,Nat.mod_add_mod] using h
  apply Nat.le_of_not_gt
  intro bad
  have g := a (d+j) (by unfold d;omega)
  rw [eq,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (by unfold d;omega)))] at g
  exact Bool.false_ne_true g

def horizon (Y : Nat) : Nat → Nat
  | 0 => Y.log2+20
  | n+1 => (28*horizon Y n+13*(Y.log2+20))/15

theorem base (Y n : Nat) : Y.log2+20≤horizon Y n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [horizon];omega

theorem jumpCap {Y n t : Nat} (nz : Y≠0) (le : t≤horizon Y n) :
    t+departure (iter F t Y)+4≤horizon Y (n+1) := by
  rw [horizon]
  have := base Y n
  by_cases h : 14*t≤Y.log2
  · have a := rawEarly h
    omega
  have a := slope nz (t:=t) (by omega)
  omega

theorem allRate (Y n : Nat) :
    15^n*(Y.log2+20+horizon Y n)≤28^n*(2*(Y.log2+20)) := by
  induction n with
  | zero => simp [horizon,Nat.two_mul]
  | succ n ih =>
    have h : 15*(Y.log2+20+horizon Y (n+1))≤28*(Y.log2+20+horizon Y n) := by
      rw [horizon];omega
    rw [Nat.pow_succ,Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_left (15^n) h) ?_
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left 28 ih

#print axioms allRate

theorem firstAge {Y : Nat} (nz : Y≠0) (n : Nat) :
    age Y (n+1)≤horizon Y n := by
  induction n with
  | zero =>
    have h := rawEarly (Y:=Y) (t:=0) (by omega)
    rw [age,evolve,age,horizon]
    omega
  | succ n ih =>
    rw [age,evolve,← Nat.add_assoc]
    exact jumpCap nz ih

theorem forced {Y n : Nat} (nz : Y≠0) (z : readBit Y 0=false)
    (s : SurvivesTo Y (horizon Y n+1)) :
    ∃ v, Chain Y 0 (n+1) v ∧ v≤horizon Y n ∧ readBit Y v=false := by
  induction n with
  | zero =>
    have h := rawEarly (Y:=Y) (t:=0) (by omega)
    have cap : 0+departure (iter F 0 Y)+4≤horizon Y 0 := by rw [horizon]; omega
    obtain ⟨u,p,b⟩ := stepAt cap z s
    exact ⟨u+10,⟨0,u,rfl,p,rfl⟩,b,p.2.1.2.2⟩
  | succ n ih =>
    have m : horizon Y n≤horizon Y (n+1) := by rw [horizon];omega
    obtain ⟨a,prev,l,zero⟩ := ih (survivesTo_mono (by omega) s)
    obtain ⟨u,h,b⟩ := stepAt (jumpCap nz l) zero s
    exact ⟨u+10,⟨a,u,prev,h,rfl⟩,by omega,h.2.1.2.2⟩

/-- Even an arbitrarily large fixed clearance follows without acceptance. -/
theorem clearance {Y n d : Nat} (nz : Y≠0) (late : Y.log2+15*d+197≤8*n) :
    departure (Spatial.orbit Y n)+d≤Y.log2+age Y n := by
  have a : 4*n≤age Y n := by
    clear late
    induction n with
    | zero => simp
    | succ n ih => rw [age];omega
  rw [evolve]
  have := slope (t:=age Y n) nz (by omega)
  omega

theorem interior_iff : MassDiverges ↔ ¬∃ Y : Nat, Y≠0 ∧ readBit Y 0=false ∧
    (∀ n, passes (Spatial.orbit Y n)) ∧
    (∀ d n, Y.log2+15*d+197≤8*n →
      departure (Spatial.orbit Y n)+d≤Y.log2+age Y n) := by
  rw [orbit_mass_iff]
  constructor
  · rintro stop ⟨Y,_,z,ok,_⟩
    obtain ⟨n,no⟩ := stop Y z
    exact no (ok n)
  intro no Y z
  apply Classical.byContradiction
  intro all
  have ok : ∀ n, passes (Spatial.orbit Y n) :=
    fun n => Classical.byContradiction (fun e => all ⟨n,e⟩)
  have nz : Y≠0 := by
    intro e
    subst Y
    exact (show ¬SurvivesTo 0 12 by decide +kernel) ((forever z).mpr ok 12)
  exact no ⟨Y,nz,z,ok,fun _ _ l => clearance nz l⟩

#print axioms firstAge
#print axioms forced
#print axioms clearance
#print axioms interior_iff
end CountLift.Header.Pullback
