import InteriorCode
import WaveGeneral
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier Repeat84 MixedClock
namespace CountLift.Header.Interior.Code
open Spatial Barrier
set_option maxHeartbeats 1600000

theorem start {X xs} (ok : run X xs) : readBit X 0=false ∧ X≠0 := by
  have e := six ok
  have a := congrArg (fun w : List Bool => w[0]?) e
  rw [List.getElem?_eq_getElem (by rw [trace_length];decide),trace_getElem _ _ _ (by decide)] at a
  refine ⟨Option.some.inj a,?_⟩
  rintro rfl
  exact (show trace 0 6≠block6 by decide +kernel) e

theorem sixOfPass {X} (ok : passes X) : trace X 6=block6 := by
  have h := (agrees X (departure X)).mp (scan_spec X _).2.1
  apply List.ext_getElem
  · rw [trace_length];rfl
  intro i l _
  rw [trace_length] at l
  rw [trace_getElem _ _ _ l]
  change readBit X i=_
  rw [h i (Nat.lt_of_lt_of_le l ok.1)]
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem realize {X n : Nat} (h : ∀ i, i≤n → passes (Spatial.orbit X i)) :
    ∃ xs, xs.length=n ∧ run X xs := by
  induction n generalizing X with
  | zero => exact ⟨[],rfl,sixOfPass (X:=X) (h 0 (by omega))⟩
  | succ n ih =>
    obtain ⟨xs,l,r⟩ := ih (X:=jump X) (fun i hi => h (i+1) (by omega))
    have ok : passes X := h 0 (by omega)
    refine ⟨(departure X/6-1)::xs,by simp [l],?_,ok,r⟩
    have := ok.1
    have := ok.2.1
    omega

theorem trim {X xs ys} (ok : run X (xs++ys)) : run X xs := by
  induction xs generalizing X with
  | nil => exact six ok
  | cons a xs ih =>
    simp only [List.cons_append,run] at ok
    exact ⟨ok.1,ok.2.1,ih ok.2.2⟩

theorem trunc (xs ys : List Nat) : code (xs++ys)%2^size xs=code xs :=
  (cylinder _ _).mp (trim (ys:=ys) ((cylinder _ _).mpr (Nat.mod_eq_of_lt (small (xs++ys)))))

theorem cost (xs ys : List Nat) (ne : code (xs++ys)≠code xs) :
    code xs+2^size xs≤code (xs++ys) := by
  have h := Nat.mod_add_div (code (xs++ys)) (2^size xs)
  rw [trunc] at h
  have p : 1≤code (xs++ys)/2^size xs := by
    apply Nat.le_of_not_gt; intro l
    rw [show code (xs++ys)/2^size xs=0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ l),Nat.mul_zero] at h
    omega
  have := Nat.mul_le_mul_left (2^size xs) p
  omega

theorem nextAge (X n : Nat) : age X (n+1)=departure X+4+age (jump X) n := by
  induction n with
  | zero => simp [age,Spatial.orbit]
  | succ n ih =>
    rw [age,ih,age,Spatial.orbit,Nat.add_assoc]

theorem sizeAge {X xs} (ok : run X xs) : size xs=age X xs.length+6 := by
  induction xs generalizing X with
  | nil => rfl
  | cons a xs ih =>
    rw [run] at ok
    rw [size,List.length_cons,nextAge,ok.1,ih ok.2.2]
    omega

theorem selfRun (xs : List Nat) : run (code xs) xs :=
  (cylinder _ _).mpr (Nat.mod_eq_of_lt (small _))

theorem stalled (xs ys : List Nat) :
    code (xs++ys)=code xs ↔ run (code xs) (xs++ys) := by
  have l : size xs≤size (xs++ys) := by
    induction xs with
    | nil => cases ys <;> simp [size] <;> omega
    | cons a xs ih => rw [List.cons_append,size,size];omega
  rw [cylinder,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (small xs)
    (Nat.pow_le_pow_right (by decide) l)),eq_comm]

theorem unique {X xs ys} (a : run X xs) (b : run X ys) (l : xs.length=ys.length) : xs=ys := by
  induction xs generalizing X ys with
  | nil => simpa using l.symm
  | cons i xs ih =>
    cases ys with
    | nil => simp at l
    | cons j ys =>
      rw [run] at a b
      have e : i=j := by have := a.1;have := b.1;omega
      rw [e,ih a.2.2 b.2.2 (by simpa using l)]

theorem onlyOne {xs ys zs : List Nat} (l : ys.length=zs.length)
    (a : code (xs++ys)=code xs) (b : code (xs++zs)=code xs) : ys=zs := by
  exact List.append_cancel_left (unique ((stalled _ _).mp a) ((stalled _ _).mp b) (by simp [l]))

theorem escape_iff : MassDiverges ↔ ∀ xs : List Nat, ∃ n, ∀ ys : List Nat,
    ys.length=n → code xs+2^size xs≤code (xs++ys) := by
  constructor
  · intro md xs
    obtain ⟨i,no⟩ := orbit_mass_iff.mp md _ (start (selfRun xs)).1
    refine ⟨i+1,fun ys l => cost xs ys ?_⟩
    intro e
    exact no (branch ((stalled _ _).mp e) i (by simp [l];omega)).1
  intro esc
  apply orbit_mass_iff.mpr
  intro X z
  apply Classical.byContradiction
  intro h
  have all : ∀ i, passes (Spatial.orbit X i) :=
    fun i => Classical.byContradiction (fun no => h ⟨i,no⟩)
  obtain ⟨xs,l,a⟩ := realize (n:=X.log2+1) (fun i _ => all i)
  have wide : X<2^size xs := by
    rw [sizeAge a,l]
    exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide)
      (by have := growth X (X.log2+1);omega))
  have same := (cylinder _ _).mp a
  rw [Nat.mod_eq_of_lt wide] at same
  obtain ⟨n,bad⟩ := esc xs
  obtain ⟨us,m,u⟩ := realize (n:=xs.length+n) (fun i _ => all i)
  have split := List.take_append_drop xs.length us
  rw [← split] at u
  have eq := unique (trim u) a (by simp [m])
  rw [eq, same] at u
  have low := (stalled _ _).mpr u
  have high := bad (us.drop xs.length) (by simp [m])
  have := Nat.two_pow_pos (size xs)
  omega

#print axioms cost
#print axioms onlyOne
#print axioms escape_iff
end CountLift.Header.Interior.Code
