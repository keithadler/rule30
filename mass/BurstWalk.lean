import BurstBound
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier MixedClock
namespace CountLift.Header.TenFilm
open Spatial Barrier
set_option maxHeartbeats 3000000

def check (X : Nat) : Bool :=
  let k := departure X
  decide (6≤k ∧ k%6=0 ∧ (X >>> k)%1024=Tiles.expected (k%2688))

theorem check_iff (X : Nat) : check X=true ↔ passes X := by
  rw [← Interior.exactTest]
  unfold check Interior.valid
  simp

/-- Consume the immediate tens and exactly one jump with at least one six. -/
def scanUntil : Nat → Nat → Option Nat
  | 0,_ => none
  | n+1,X =>
    if check X then
      if departure X=6 then scanUntil n (jump X) else some (jump X)
    else none

def fuel (X : Nat) := ((62*weight X 0)/35-(X.log2+176))/10+1
def step (X : Nat) := scanUntil (fuel X) X

theorem successful {X Z f : Nat} (h : scanUntil f X=some Z) :
    ∃ j, j<f ∧ Z=Spatial.orbit X (j+1) ∧ Good X (j+1) ∧
      (∀ i, i<j → immediate X i) ∧ ¬immediate X j := by
  induction f generalizing X with
  | zero => contradiction
  | succ f ih =>
    rw [scanUntil] at h
    split at h
    · rename_i yes
      have g := (Interior.exactTest X).mpr ((check_iff X).mp yes)
      split at h
      · rename_i d
        obtain ⟨j,l,e,p,q,r⟩ := ih h
        refine ⟨j+1,by omega,by rw [Spatial.orbit];exact e,?_,?_,by unfold immediate;rw [Spatial.orbit];exact r⟩
        · intro i le
          cases i with
          | zero => exact g
          | succ i => rw [Spatial.orbit];exact p i (by omega)
        intro i le
        cases i with
        | zero => exact d
        | succ i => unfold immediate;rw [Spatial.orbit];exact q i (by omega)
      · rename_i d
        refine ⟨0,by omega,(Option.some.inj h).symm,?_,by intro i l;omega,d⟩
        intro i l
        rw [show i=0 by omega]; exact g
    cases h

theorem exhausted {X f : Nat} (ok : ∀ i, passes (Spatial.orbit X i))
    (h : scanUntil f X=none) : Ten X (10*f) := by
  induction f generalizing X with
  | zero => intro i l;omega
  | succ f ih =>
    have pass : passes X := ok 0
    rw [scanUntil,ite_eq_left ((check_iff X).mpr pass)] at h
    split at h
    · rename_i e
      have g := ih (X:=jump X) (fun i => ok (i+1)) h
      rw [jump,e] at g
      intro i l
      by_cases a : i<10
      · exact tenBlock pass e i a
      have b := g (i-10) (by omega)
      rwa [reading,show 6+4+(i-10)=i by omega,show (i-10)%10=i%10 by omega] at b
    cases h

theorem progress {X : Nat} (ok : ∀ i, passes (Spatial.orbit X i)) :
    ∃ Z, step X=some Z ∧ ∀ i, passes (Spatial.orbit Z i) := by
  cases h : step X with
  | none =>
    have nz : X≠0 := by
      intro e
      have p : passes X := ok 0
      rw [e] at p
      exact (show ¬SurvivesTo 0 2 by decide +kernel)
        (survivesTo_mono (by omega) ((pass_iff (by rfl : readBit 0 0=false)).mp p))
    have r := stretch (t:=0) nz (exhausted ok h)
    unfold fuel weight at *
    omega
  | some Z =>
    obtain ⟨j,_,e,_⟩ := successful h
    refine ⟨Z,rfl,?_⟩
    intro i
    rw [e,← Interior.shift]
    exact ok _

def rounds : Nat → Nat → Option Nat
  | 0,X => some X
  | n+1,X => (step X).bind (rounds n)

theorem covers {X Z n : Nat} (h : rounds n X=some Z) : Good X n := by
  induction n generalizing X with
  | zero => intro i l;omega
  | succ n ih =>
    rw [rounds] at h
    cases e : step X with
    | none => rw [e] at h;cases h
    | some U =>
      rw [e,Option.bind_some] at h
      obtain ⟨j,_,eq,ok,_⟩ := successful e
      intro i l
      by_cases short : i<j+1
      · exact ok i short
      have a := ih h (i-(j+1)) (by omega)
      rwa [eq,← Interior.shift,Nat.add_sub_of_le (by omega : j+1≤i)] at a

theorem alive {X : Nat} (ok : ∀ i, passes (Spatial.orbit X i)) (n : Nat) :
    ∃ Z, rounds n X=some Z := by
  induction n generalizing X with
  | zero => exact ⟨X,rfl⟩
  | succ n ih =>
    obtain ⟨U,h,a⟩ := progress ok
    rw [rounds,h,Option.bind_some]
    exact ih a

theorem rounds_iff : MassDiverges ↔ ∀ X, readBit X 0=false → ∃ n, rounds n X=none := by
  rw [orbit_mass_iff]
  constructor
  · intro stop X z
    obtain ⟨i,bad⟩ := stop X z
    refine ⟨i+1,?_⟩
    cases h : rounds (i+1) X with
    | none => rfl
    | some Z => exact False.elim (bad ((Interior.exactTest _).mp (covers h i (by omega))))
  intro stop X z
  obtain ⟨n,h⟩ := stop X z
  apply Classical.byContradiction
  intro no
  have ok : ∀ i, passes (Spatial.orbit X i) :=
    fun i => Classical.byContradiction (fun e => no ⟨i,e⟩)
  obtain ⟨Z,g⟩ := alive ok n
  rw [g] at h
  cases h

#print axioms successful
#print axioms progress
#print axioms rounds_iff
end CountLift.Header.TenFilm
