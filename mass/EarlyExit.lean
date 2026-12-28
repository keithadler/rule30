import MassFrontier
open Ruliology.CellularAutomata
open Rule30ZeroBoundary Rule30ZeroBoundary.IntegerForm
open Rule30ZeroCoastBridge MassFrontier
namespace EarlyExit

def push (h b : Nat) (v : Bool) := (v.toNat <<< h) ||| b

def codes : List Nat := [
  991723548892286608169442835160824830,
  1244832567481129680739275110535330814,
  1244832567481129680739275110535331774,
  1324030547838515576395394600230910974,
  1327909317217686922795763051802852350,
  1327909317217686922795763051802853310]

def checkTree (m : Nat) : Nat → Nat → Nat → Bool → Nat → Bool
  | 0, h, b, _, _ => decide (m < weight h 0 b ∨ (m = weight h 0 b ∧ b ∈ codes))
  | k+1, h, b, odd, age =>
    if h ≥ 88 && !odd && age == 2 && decide (m < weight h 0 b) then true
    else
      let child (v : Bool) :=
        match nextAge odd age v with
        | none => true
        | some a => checkTree m k (h+1) (push h b v) (!odd) a
      child false && child true


theorem packed_push (p : List Bool) (v : Bool) :
    pack (p ++ [v]) = push p.length (pack p) v := by
  induction p with
  | nil => simp [pack, push]
  | cons a p ih =>
    simp only [List.cons_append, pack, ih, push, List.length_cons,
      Nat.shiftLeft_or_distrib, Nat.or_assoc]
    simp [Nat.shiftLeft_eq, Nat.pow_succ, Nat.mul_assoc]

theorem next_valid (odd : Bool) (age : Nat) (v : Bool) (r : List Bool)
    (ok : acceptRest odd age (v :: r) = true) :
    ∃ a, nextAge odd age v = some a ∧ acceptRest (!odd) a r = true := by
  cases odd with
  | true => cases v <;> simp_all [acceptRest, nextAge]
  | false =>
    simp only [acceptRest] at ok
    unfold nextAge
    cases h : gateNext age (!v) with
    | none => simp [h] at ok
    | some a => exact ⟨a, by simp, by simpa [h] using ok⟩

theorem sound (m y H : Nat) (r p : List Bool) (odd : Bool) (a : Nat)
    (eq : trace y H = p ++ r) (ok : acceptRest odd a r = true)
    (yes : checkTree m r.length p.length (pack p) odd a = true) :
    m < popcount y ∨ (m ≤ popcount y ∧ pack (trace y H) ∈ codes) := by
  induction r generalizing p odd a
  all_goals
    have stop (heavy : decide (m < weight p.length 0 (pack p)) = true) : m < popcount y := by
      have bound : p.length ≤ H := by
        have e := congrArg List.length eq
        rw [trace_length, List.length_append] at e
        omega
      have f := trace_take y p.length H bound
      rw [eq, List.take_left] at f
      rw [decide_eq_true_eq, show pack p = pack (trace y p.length) from congrArg pack f,
        exact_weight] at heavy
      exact Nat.lt_of_lt_of_le heavy (popcount_mod_pow2_le y _)
  case nil =>
    rw [List.append_nil] at eq
    have len := trace_length y H
    rw [← eq, len, List.length_nil, checkTree, decide_eq_true_eq, exact_weight] at yes
    have le := popcount_mod_pow2_le y H
    rcases yes with h | ⟨h,hm⟩
    · exact Or.inl (Nat.lt_of_lt_of_le h le)
    · exact Or.inr ⟨by omega,hm⟩
  case cons v r ih =>
    obtain ⟨a',ha,ok'⟩ := next_valid odd a v r ok
    rw [List.length_cons, checkTree] at yes
    split at yes
    · rename_i h
      simp only [Bool.and_eq_true] at h
      exact Or.inl (stop h.2)
    · apply ih (p ++ [v]) (!odd) a' (by simpa using eq) ok'
      rw [packed_push, List.length_append, List.length_singleton]
      cases v <;> simp only [ha, Bool.and_eq_true] at yes
      · exact yes.1
      · exact yes.2

theorem cert (m k : Nat) (h : checkTree m k 1 0 true 0 = true) (y : Nat)
    (surv : SurvivesTo y (k+1)) :
    m < popcount y ∨ (m ≤ popcount y ∧ pack (trace y (k+1)) ∈ codes) := by
  unfold SurvivesTo at surv
  rw [trace, accept, Bool.and_eq_true] at surv
  have first : y.testBit 0 = false := by simpa using surv.1
  exact sound m y (k+1) (trace (F y) k) [false] true 0
    (by rw [trace,first]; rfl) surv.2 (by rw [trace_length]; exact h)

theorem witness : ¬ NoMass 42 119 := by
  intro bad
  exact bad 12656567125877899324213190404833622 (by decide +kernel) (by decide +kernel)
#print axioms cert
#print axioms witness
-- Isolate subtrees before kernel evaluation to limit peak memory.
private theorem branch (m k h b : Nat) (odd : Bool) (a : Nat)
    (kids : ∀ v q, nextAge odd a v = some q →
      checkTree m k (h+1) (push h b v) (!odd) q = true) :
    checkTree m (k+1) h b odd a = true := by
  rw [checkTree]
  split
  · rfl
  · rw [Bool.and_eq_true]
    constructor
    · dsimp only
      cases e : nextAge odd a false with
      | none => rfl
      | some q => exact kids _ _ e
    · dsimp only
      cases e : nextAge odd a true with
      | none => rfl
      | some q => exact kids _ _ e

private theorem odd (m k h b a : Nat)
    (h1 : checkTree m k (h+1) (push h b true) false a = true)
    : checkTree m (k+1) h b true a = true := by
  apply branch
  intro v q e
  cases v <;> simp [nextAge] at e <;> subst q <;> assumption

private theorem e0 (m k h b : Nat)
    (h1 : checkTree m k (h+1) (push h b true) true 1 = true)
    : checkTree m (k+1) h b false 0 = true := by
  apply branch
  intro v q e
  cases v <;> simp [nextAge,gateNext] at e <;> subst q <;> assumption

private theorem e1 (m k h b : Nat)
    (h1 : checkTree m k (h+1) (push h b true) true 2 = true)
    : checkTree m (k+1) h b false 1 = true := by
  apply branch
  intro v q e
  cases v <;> simp [nextAge,gateNext] at e <;> subst q <;> assumption

private theorem e2 (m k h b : Nat)
    (h0 : checkTree m k (h+1) (push h b false) true 0 = true)
    (h1 : checkTree m k (h+1) (push h b true) true 3 = true)
    : checkTree m (k+1) h b false 2 = true := by
  apply branch
  intro v q e
  cases v <;> simp [nextAge,gateNext] at e <;> subst q <;> assumption

private theorem e3 (m k h b : Nat)
    (h1 : checkTree m k (h+1) (push h b true) true 4 = true)
    : checkTree m (k+1) h b false 3 = true := by
  apply branch
  intro v q e
  cases v <;> simp [nextAge,gateNext] at e <;> subst q <;> assumption

private theorem e4 (m k h b : Nat)
    (h0 : checkTree m k (h+1) (push h b false) true 0 = true)
    : checkTree m (k+1) h b false 4 = true := by
  apply branch
  intro v q e
  cases v <;> simp [nextAge,gateNext] at e <;> subst q <;> assumption

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 3000000 in
theorem computed : checkTree 43 119 1 0 true 0 = true := by
  all_goals
    apply odd; apply e0; apply odd; apply e1; apply odd; apply e2
    rotate_left
    apply odd; apply e3; apply odd; apply e4
  all_goals
    apply odd; apply e0; apply odd; apply e1; apply odd; apply e2
    rotate_left
    apply odd; apply e3; apply odd; apply e4
  all_goals
    apply odd; apply e0; apply odd; apply e1; apply odd; apply e2
    rotate_left
    apply odd; apply e3; apply odd; apply e4
  all_goals
    apply odd; apply e0; apply odd; apply e1; apply odd; apply e2
    rotate_left
    apply odd; apply e3; apply odd; apply e4
  all_goals
    apply odd; apply e0; apply odd; apply e1; apply odd; apply e2
    rotate_left
    apply odd; apply e3; apply odd; apply e4
  all_goals decide +kernel


#print axioms computed

/-- True if a shifted trace disagrees with the next one on their overlap. -/
def mismatch (x y d : Nat) :=
  (List.range (120-d)).any (fun i => x.testBit (d+i) != y.testBit i)

def separated : Bool :=
  (List.range 95).all fun k => codes.all fun x => codes.all fun y => mismatch x y (k+1)

set_option maxRecDepth 100000 in
theorem apart : separated = true := by decide +kernel

theorem no_overlap (y d : Nat) (hd : 0 < d) (hi : d < 96)
    (h : pack (trace y 120) ∈ codes)
    (h' : pack (trace (iter F d y) 120) ∈ codes) : False := by
  have ha := apart
  simp only [separated, List.all_eq_true, List.mem_range] at ha
  have e := ha (d-1) (by omega) _ h _ h'
  rw [Nat.sub_add_cancel hd, mismatch, List.any_eq_true] at e
  obtain ⟨i,hi,ne⟩ := e
  rw [List.mem_range] at hi
  rw [packed_bit _ _ (by rw [trace_length]; omega),
    packed_bit _ _ (by rw [trace_length]; omega),
    trace_getElem y 120 (d+i) (by omega), trace_getElem (iter F d y) 120 i (by omega),
    iter_F_add] at ne
  simp at ne
#print axioms no_overlap

def seeds : List Nat := [
  344963566072106867550164955474919766,
  677270565018335835776116720545005910,
  789392664465045212654365558483943766,
  789392664465045212654365564810445078,
  1038622913674716938823829382286508374,
  1038622913674716938823829388613009686]

set_option maxRecDepth 20000 in
theorem table : (codes.all fun b => seeds.any fun z =>
    decide (z < 2^120 ∧ pack (trace z 120) = b ∧ popcount z = 43 ∧
      SurvivesTo z 120 ∧ ¬ SurvivesTo z 123)) = true := by decide +kernel

theorem dies (y : Nat) (h : pack (trace y 120) ∈ codes) :
    ¬ SurvivesTo (y % 2^120) 123 := by
  have htab := table
  rw [List.all_eq_true] at htab
  have e := htab _ h
  rw [List.any_eq_true] at e
  obtain ⟨z,_,hz⟩ := e
  rw [decide_eq_true_eq] at hz
  obtain ⟨lt,eq,_,_,fail⟩ := hz
  have tr : trace z 120 = trace y 120 := by
    apply List.ext_getElem
    · simp [trace_length]
    · intro i hi hj
      rw [← packed_bit _ _ hi, ← packed_bit _ _ hj, eq]
  have same := (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection 120 z y []).1.mp tr
  rw [Nat.mod_eq_of_lt lt] at same
  rwa [← same]

theorem prefix_bound (y : Nat) (h : SurvivesTo y 120) :
    43 ≤ popcount (y % 2^120) ∧
    (popcount (y % 2^120) ≤ 43 → pack (trace y 120) ∈ codes) := by
  have e := cert 43 119 computed _ ((survivesTo_mod_pow2 y 120).mpr h)
  change 43 < popcount (y % 2^120) ∨ (43 ≤ popcount (y % 2^120) ∧
    pack (trace (y % 2^120) 120) ∈ codes) at e
  rw [trace_mod_pow2] at e
  rcases e with he | ⟨he,hm⟩
  · exact ⟨by omega,fun _ => by omega⟩
  · exact ⟨he,fun _ => hm⟩

def minimum (y : Nat) := SurvivesTo y 120 ∧ popcount (y % 2^120) ≤ 43

theorem spacing96 (y d : Nat) (hd : 0 < d)
    (h : minimum y) (h' : minimum (iter F d y)) : 96 ≤ d := by
  apply Nat.le_of_not_gt
  intro hi
  exact no_overlap y d hd hi ((prefix_bound y h.1).2 h.2)
    ((prefix_bound _ h'.1).2 h'.2)

theorem forced_bit (y : Nat)
    (h : minimum y) (later : SurvivesTo y 123) :
    2^120 ≤ y % 2^123 := by
  apply Nat.le_of_not_gt
  intro small
  have die := dies y ((prefix_bound _ h.1).2 h.2)
  have sub := Nat.mod_mod_of_dvd y (Nat.pow_dvd_pow 2 (by decide : 120 ≤ 123))
  rw [Nat.mod_eq_of_lt small] at sub
  rw [← sub] at die
  exact die ((survivesTo_mod_pow2 y 123).mpr later)

theorem no43 : NoMass 43 123 := by
  intro y small later
  have hs := survivesTo_mono (by decide : 120 ≤ 123) later
  have upper := Nat.le_trans (popcount_mod_pow2_le y 120) small
  have gain := popcount_mod_pow2_lt (forced_bit y ⟨hs,upper⟩ later)
  rw [Nat.mod_mod_of_dvd y (Nat.pow_dvd_pow 2 (by decide : 120 ≤ 123))] at gain
  have lower := (prefix_bound y hs).1
  have bound := popcount_mod_pow2_le y 123
  omega

theorem sharp43 : ¬ NoMass 43 122 := by
  intro bad
  exact bad 677270565018335835776116720545005910 (by decide +kernel) (by decide +kernel)

#print axioms spacing96
#print axioms forced_bit
#print axioms no43
#print axioms sharp43

theorem no42 : NoMass 42 120 := by
  intro y small h
  have lo := (prefix_bound y h).1
  have hi := popcount_mod_pow2_le y 120
  omega

theorem exact42 (h : Nat) : NoMass 42 h ↔ 120 ≤ h := threshold no42 witness h
theorem exact43 (h : Nat) : NoMass 43 h ↔ 123 ≤ h := threshold no43 sharp43 h

#print axioms exact42
#print axioms exact43

/-- The separation cannot be improved even with 216 observations. -/
def example96 : Nat := 10204595298032521195200718794434280867602308577115173565144990038

set_option maxRecDepth 20000 in
theorem tight96 : SurvivesTo example96 216 ∧ minimum example96 ∧
    minimum (iter F 96 example96) := by
  unfold minimum
  decide +kernel
#print axioms tight96

end EarlyExit
