import InteriorOrbit
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier Repeat84 MixedClock
namespace CountLift.Header.Interior.Code
open Spatial Barrier
set_option maxHeartbeats 1600000

/-- Each digit counts the sixes before the next ten. -/
def word : List Nat → List Bool
  | [] => block6
  | a::xs => trace (rep wave (6*a+1) 0) (6*a) ++ (block10 ++ word xs)

def run (X : Nat) : List Nat → Prop
  | [] => trace X 6=block6
  | a::xs => departure X=6*a+6 ∧ passes X ∧ run (jump X) xs

def size : List Nat → Nat
  | [] => 6
  | a::xs => 6*a+10+size xs

theorem length (xs : List Nat) : (word xs).length=size xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [word,size,List.length_append,List.length_append,trace_length,ih]
    have : block10.length=10 := rfl
    omega

theorem front {X d : Nat} (dv : d%6=0) (b : X%2^(d+16)=signature d) :
    departure X=d+6 ∧ passes X := by
  obtain ⟨p,h⟩ := (signature_iff _ _).mp b
  have tick (j : Nat) (l : j≤6) : readBit X (d+j)=clock j ∨ (j=6 ∧ readBit X (d+j)=true) := by
    have e := congrArg (fun w : List Bool => w[j]?) h
    rw [List.getElem?_eq_getElem (by rw [trace_length];omega),trace_getElem _ _ _ (by omega)] at e
    change some (readBit (iter F d X) j)=_ at e
    rw [reading] at e
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [block10,clock] at e ⊢ <;> simp [e]
  have k : departure X=d+6 := by
    apply Nat.le_antisymm
    · apply Nat.le_of_not_gt
      intro gt
      have f := (agrees X _).mp (scan_spec X _).2.1 _ gt
      have e := congrArg (fun w : List Bool => w[6]?) h
      rw [List.getElem?_eq_getElem (by rw [trace_length];decide),trace_getElem _ _ _ (by decide)] at e
      change some (readBit (iter F d X) 6)=some true at e
      rw [reading,f,show clock (d+6)=false by simp [clock,dv]] at e
      exact Bool.false_ne_true (Option.some.inj e)
    apply Nat.le_of_not_gt
    intro lt
    apply (scan_spec X _).2.2 (found X)
    apply (agrees X (d+6)).mpr _ _ lt
    intro i hi
    by_cases l : i<d
    · exact p i l
    have eq := (tick (i-d) (by omega)).resolve_right (by omega)
    rw [Nat.add_sub_of_le (by omega)] at eq
    simpa only [clock,show (i-d)%6=i%6 by omega] using eq
  refine ⟨k,?_⟩
  unfold passes
  simp only [k]
  exact ⟨by omega,by omega,by simpa [Nat.add_assoc] using b⟩

theorem sixPrefix (xs : List Nat) : (word xs).take 6=block6 := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    cases a with
    | zero => rfl
    | succ n =>
      rw [word,List.take_append_of_le_length (by rw [trace_length];omega)]
      let Z := rep wave (6*(n+1)+1) 0
      have e : (trace Z (6*(n+1))).take 6=trace Z 6 := by
        rw [show 6*(n+1)=6+6*n by omega,trace_add,
          List.take_append_of_le_length (by rw [trace_length];omega),List.take_of_length_le (by rw [trace_length];omega)]
      refine e.trans ?_
      apply List.ext_getElem
      · rw [trace_length];rfl
      intro i l h
      rw [trace_length] at l
      rw [trace_getElem _ _ _ l]
      change readBit Z i=_
      rw [wave_read _ _ i (by omega)]
      rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem cut (X m n : Nat) (h : m≤n) : (trace X n).take m=trace X m := by
  conv => lhs; rw [show n=m+(n-m) by omega,trace_add,
    List.take_append_of_le_length (by rw [trace_length];omega),List.take_of_length_le (by rw [trace_length];omega)]

theorem decode (X : Nat) (xs : List Nat) : run X xs ↔ trace X (size xs)=word xs := by
  induction xs generalizing X with
  | nil => rfl
  | cons a xs ih =>
    let d := 6*a
    let Z := rep wave (d+1) 0
    have sig : X%2^(d+16)=signature d ↔ trace X (d+16)=trace Z d ++ (block10 ++ block6) := by
      obtain ⟨l,h⟩ := seedOfTrace_spec (trace Z d ++ (block10 ++ block6))
      rw [List.length_append,trace_length,show (block10++block6).length=16 by rfl] at l h
      unfold signature
      rw [← h, (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1,Nat.mod_eq_of_lt l,h]
    rw [run,word,size,ih]
    change departure X=d+6 ∧ passes X ∧ _ ↔ trace X (d+10+size xs)=trace Z d ++ _
    constructor
    · rintro ⟨k,ok,t⟩
      have b := ok.2.2
      rw [k,show d+6+10=d+16 by omega,Nat.add_sub_cancel] at b
      have g := congrArg (List.take (d+10)) (sig.mp b)
      rw [cut _ _ _ (by omega),List.take_append,trace_length,show d+10-d=10 by omega] at g
      unfold jump at t
      rw [k,show d+6+4=d+10 by omega] at t
      rw [trace_add,g,t]
      simp [List.take_of_length_le (show (trace Z d).length≤d+10 by rw [trace_length];omega),
        show (block10++block6).take 10=block10 by rfl]
    intro h
    have l : 6≤size xs := by cases xs <;> simp [size] <;> omega
    have g := congrArg (List.take (d+16)) h
    rw [cut _ _ _ (by omega),List.take_append,trace_length,show d+16-d=16 by omega,
      List.take_of_length_le (by rw [trace_length];omega : (trace Z d).length≤d+16),
      List.take_append,show block10.length=10 by rfl,show 16-10=6 by rfl,sixPrefix,
      show block10.take 16=block10 by rfl] at g
    obtain ⟨k,ok⟩ := front (by unfold d;omega) (sig.mpr g)
    refine ⟨k,ok,?_⟩
    unfold jump
    rw [k,show d+6+4=d+10 by omega]
    rw [trace_add] at h
    have eq := congrArg (List.drop (d+10)) h
    simp [List.drop_append,trace_length, List.drop_of_length_le] at eq
    exact eq

def code (xs : List Nat) := seedOfTrace (word xs)

theorem small (xs : List Nat) : code xs<2^size xs := by
  simpa only [length,code] using (seedOfTrace_spec (word xs)).1

theorem cylinder (X : Nat) (xs : List Nat) : run X xs ↔ X%2^size xs=code xs := by
  have h : trace (code xs) (size xs)=word xs := by
    simpa only [length,code] using (seedOfTrace_spec (word xs)).2
  rw [decode,← h,(trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1,Nat.mod_eq_of_lt (small xs)]

theorem anyHead (xs : List Nat) (H : Nat) :
    ∃ X, run X xs ∧ X >>> size xs=H ∧
      ∀ Z, run Z xs → Z >>> size xs=H → Z=X := by
  refine ⟨code xs+2^size xs*H,?_,?_,?_⟩
  · rw [cylinder,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (small xs)]
  · rw [Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ (by exact Nat.two_pow_pos _),
      Nat.div_eq_of_lt (small xs),Nat.zero_add]
  intro Z ok top
  rw [Nat.shiftRight_eq_div_pow] at top
  rw [← (cylinder _ _).mp ok,← top,Nat.mod_add_div]

theorem six {X xs} (ok : run X xs) : trace X 6=block6 := by
  have h := congrArg (List.take 6) ((decode _ _).mp ok)
  rw [cut _ _ _ (by cases xs <;> simp [size] <;> omega),sixPrefix] at h
  exact h

theorem branch {X xs} (ok : run X xs) (i : Nat) (l : i<xs.length) :
    passes (Spatial.orbit X i) ∧ departure (Spatial.orbit X i)=6*xs[i]+6 := by
  induction xs generalizing X i with
  | nil => simp at l
  | cons a xs ih =>
    rw [run] at ok
    cases i with
    | zero => exact ⟨ok.2.1,ok.1⟩
    | succ i => exact ih ok.2.2 i (by simpa using l)

#print axioms cylinder
#print axioms anyHead
#print axioms branch
end CountLift.Header.Interior.Code
