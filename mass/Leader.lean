import Ruliology.CellularAutomata.Rule30ZeroCoastBridge

/-! One-step tests on one seed per horizon. The tie break is essential. -/
open Ruliology.CellularAutomata.Rule30ZeroCoastBridge
namespace MassFrontier

def Leader (h y : Nat) : Prop :=
  SurvivesTo y h ∧ ∀ z, SurvivesTo z h →
    popcount y < popcount z ∨ (popcount y = popcount z ∧ y ≤ z)

private theorem least (p : Nat → Prop) (ex : ∃ n, p n) :
    ∃ n, p n ∧ ∀ m, p m → n ≤ m := by
  obtain ⟨n,hn⟩ := ex
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases smaller : ∃ m, m < n ∧ p m
    · obtain ⟨m,lt,hm⟩ := smaller
      exact ih m lt hm
    · exact ⟨n,hn,fun m hm => Nat.le_of_not_lt (fun lt => smaller ⟨m,lt,hm⟩)⟩

private def shortWord : Nat → List Bool
  | 0 => [false]
  | n+1 => false :: true :: true :: true :: true :: true :: (shortWord n)

private theorem short_ok (n : Nat) :
    n ≤ (shortWord n).length ∧ accept (shortWord n) = true := by
  induction n with
  | zero => decide
  | succ n ih =>
    constructor
    · simp only [shortWord, List.length_cons]; omega
    · cases n <;> exact ih.2

theorem exists_leader (h : Nat) : ∃ y, Leader h y := by
  let w := shortWord h
  obtain ⟨_,tr⟩ := seedOfTrace_spec w
  have hs : SurvivesTo (seedOfTrace w) w.length := by
    unfold SurvivesTo
    rw [tr]
    exact (short_ok h).2
  obtain ⟨m,hm,minm⟩ := least (fun m => ∃ y, SurvivesTo y h ∧ popcount y = m)
    ⟨_,_,survivesTo_mono (short_ok h).1 hs,rfl⟩
  obtain ⟨y,⟨sy,py⟩,miny⟩ := least (fun y => SurvivesTo y h ∧ popcount y = m) hm
  refine ⟨y,sy,fun z sz => ?_⟩
  have lb := minm (popcount z) ⟨z,sz,rfl⟩
  by_cases eq : popcount z = m
  · exact Or.inr ⟨py.trans eq.symm,miny z ⟨sz,eq⟩⟩
  · exact Or.inl (by omega)

theorem unique {h y z : Nat} (a : Leader h y) (b : Leader h z) : y = z := by
  have := a.2 z b.1
  have := b.2 y a.1
  omega

theorem retained {h y k : Nat} (a : Leader h y) (le : h ≤ k)
    (s : SurvivesTo y k) : Leader k y :=
  ⟨s, fun z hz => a.2 z (survivesTo_mono le hz)⟩

/-- The selected seed never needs more than h bits. -/
theorem bounded {h y : Nat} (a : Leader h y) : y < 2^h := by
  have := a.2 _ ((survivesTo_mod_pow2 y h).mpr a.1)
  by_cases lt : y < 2^h
  · exact lt
  · have := popcount_mod_pow2_lt (Nat.le_of_not_lt lt)
    omega

def Exit (h : Nat) : Prop := ∀ y, Leader h y → ¬ SurvivesTo y (h+1)
def FrequentExits : Prop := ∀ k : Nat, ∃ h, k ≤ h ∧ Exit h

theorem exits_of_mass (md : MassDiverges) : FrequentExits := by
  intro k
  apply Classical.byContradiction
  intro bad
  have next (h : Nat) (hk : k ≤ h) : ∃ y, Leader h y ∧ SurvivesTo y (h+1) := by
    apply Classical.byContradiction
    intro none
    exact bad ⟨h,hk,fun y a s => none ⟨y,a,s⟩⟩
  obtain ⟨y,a,_⟩ := next k (by omega)
  have stays (j : Nat) : Leader (k+j) y := by
    induction j with
    | zero => exact a
    | succ j ih =>
      obtain ⟨z,b,s⟩ := next (k+j) (by omega)
      rw [← unique ih b] at s
      exact retained ih (by omega) s
  obtain ⟨H,kill⟩ := md (popcount y)
  exact kill y (by omega) (survivesTo_mono (by omega : H ≤ k+H) (stays H).1)

/-- At a known lower bound m, only ties at m+1 need be eliminated.
After each selected exit, all survivors at that weight have a larger code. -/
theorem raise (ex : FrequentExits) {m k : Nat} (no : NoMass m k) :
    ∃ h, NoMass (m+1) h := by
  have prune (b : Nat) : ∃ h, k ≤ h ∧ ∀ y, popcount y ≤ m+1 → SurvivesTo y h → b ≤ y := by
    induction b with
    | zero => exact ⟨k, Nat.le_refl _, fun _ _ _ => Nat.zero_le _⟩
    | succ b ih =>
      obtain ⟨j,hj,hb⟩ := ih
      obtain ⟨h,le,die⟩ := ex j
      refine ⟨h+1,by omega,?_⟩
      intro y hy sy
      have low := hb y hy (survivesTo_mono (by omega) sy)
      apply Nat.lt_of_le_of_ne low
      intro eq
      refine die y ?_ sy
      refine ⟨survivesTo_mono (by omega) sy, ?_⟩
      intro z sz
      have high : m < popcount z :=
        Nat.lt_of_not_ge fun small => no z small (survivesTo_mono (by omega) sz)
      by_cases hz : popcount z ≤ m+1
      · have := hb z hz (survivesTo_mono le sz)
        omega
      · omega
  obtain ⟨h,le,bound⟩ := prune (2^k)
  refine ⟨h,fun y hy sy => ?_⟩
  exact Nat.not_lt_of_ge (bound y hy sy)
    (noMass_prefix_box no hy (survivesTo_mono le sy))

theorem mass_iff_exits : MassDiverges ↔ FrequentExits :=
  ⟨exits_of_mass, fun ex => massDiverges_iff_uniform_noMass_step.mpr
    (fun _ _ no => raise ex no)⟩
#print axioms mass_iff_exits
end MassFrontier

namespace MassFrontier

/-- n distinct increasing one-step deaths in [k,H). Any lightest seed may die. -/
def Deaths : Nat → Nat → Nat → Prop
  | 0, k, H => k ≤ H
  | n+1, k, H => ∃ h y, k ≤ h ∧ SurvivesTo y h ∧
      (∀ z, SurvivesTo z h → popcount y ≤ popcount z) ∧
      ¬ SurvivesTo y (h+1) ∧ Deaths n (h+1) H

theorem ordered {n k H : Nat} (ds : Deaths n k H) : k ≤ H := by
  induction n generalizing k with
  | zero => exact ds
  | succ n ih =>
    obtain ⟨_,_,_,_,_,_,tail⟩ := ds
    have := ih tail
    omega

/-- Every death consumes a distinct candidate from the original list
as long as the end horizon still has a survivor within the budget. -/
theorem count_deaths {n k H M : Nat} (ds : Deaths n k H) (xs : List Nat)
    (covers : ∀ y, popcount y ≤ M → SurvivesTo y k → y ∈ xs)
    {z : Nat} (mass : popcount z ≤ M) (alive : SurvivesTo z H) : n < xs.length := by
  induction n generalizing k xs with
  | zero =>
    exact List.length_pos_of_mem (covers z mass (survivesTo_mono (ordered ds) alive))
  | succ n ih =>
    obtain ⟨h,y,le,sy,light,dead,tail⟩ := ds
    have late := ordered tail
    have mem := covers y (Nat.le_trans (light z (survivesTo_mono (by omega) alive)) mass)
      (survivesTo_mono le sy)
    have smaller := ih tail (xs.erase y) (by
      intro u mu su
      have ne : u ≠ y := by intro e; subst u; exact dead su
      exact (List.mem_erase_of_ne ne).mpr (covers u mu (survivesTo_mono (by omega) su)))
    rw [List.length_erase_of_mem mem] at smaller
    omega

def ties (m k : Nat) : List Nat :=
  (survivingSeeds k).filter (fun y => decide (popcount y = m+1))

theorem raise_by_count {m k H : Nat} (no : NoMass m k)
    (ds : Deaths (ties m k).length k H) : NoMass (m+1) H := by
  intro z mass alive
  have impossible := count_deaths ds (ties m k) (by
    intro y my sy
    have lt := noMass_prefix_box no my sy
    have lb : m < popcount y := Nat.lt_of_not_ge (fun small => no y small sy)
    exact List.mem_filter.mpr ⟨(mem_survivingSeeds_iff_and_survivesTo_iff k y).1.mpr
      ⟨lt,sy⟩, decide_eq_true (by omega)⟩) mass alive
  exact Nat.lt_irrefl _ impossible

#print axioms exists_leader
#print axioms raise_by_count
end MassFrontier

namespace MassFrontier
/-- Tie-free version suggested in the parallel Formalize discussion. -/
def AnyMinExits : Prop :=
  ∀ k : Nat, ∃ h y, k ≤ h ∧ SurvivesTo y h ∧
    (∀ z, SurvivesTo z h → popcount y ≤ popcount z) ∧ ¬ SurvivesTo y (h+1)

theorem mass_iff_any_min : MassDiverges ↔ AnyMinExits := by
  constructor
  · intro md k
    obtain ⟨h,le,die⟩ := exits_of_mass md k
    obtain ⟨y,hy⟩ := exists_leader h
    exact ⟨h,y,le,hy.1,fun z hz => by have := hy.2 z hz; omega,die y hy⟩
  · intro often
    have many (n k : Nat) : ∃ H, Deaths n k H := by
      induction n generalizing k with
      | zero => exact ⟨k,Nat.le_refl _⟩
      | succ n ih =>
        obtain ⟨h,y,le,sy,low,dead⟩ := often k
        obtain ⟨H,tail⟩ := ih (h+1)
        exact ⟨H,h,y,le,sy,low,dead,tail⟩
    apply massDiverges_iff_uniform_noMass_step.mpr
    intro m k lower
    obtain ⟨H,ds⟩ := many (ties m k).length k
    exact ⟨H,raise_by_count lower ds⟩

#print axioms mass_iff_any_min
end MassFrontier
