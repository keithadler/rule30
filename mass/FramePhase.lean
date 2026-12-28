import Frame80
import SampleTest
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins Adjacent MassFrontier HeadBand FiniteTransfer
namespace Frame80

theorem cycle : s100.all (fun h => decide (iterR 8 h = h)) = true := by decide +kernel

theorem member {y k : Nat} (s : Immortal y) (big : y.log2+324≤k) :
    headAt y k ∈ s100 :=
  g100.2 y (nonzero s) (k-y.log2) (k-99) (by omega) (by omega)

theorem advance {y k : Nat} (big : y.log2+324≤k) (r : Nat) :
    headAt y (k+r) = iterR r (headAt y k) := by
  unfold headAt
  rw [show k+r-y.log2=k-y.log2+r by omega,iter_F_add,
    show k+r-99=k-99+r by omega,iter_F_shiftRight]

theorem repeatHead {y k : Nat} (s : Immortal y) (big : y.log2+324≤k) (r : Nat) :
    headAt y (k+8*r) = headAt y k := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show k+8*(r+1)=k+8*r+8 by omega,advance (by omega : y.log2+324≤k+8*r),ih]
    exact of_decide_eq_true (List.all_eq_true.mp cycle _ (member s big))

def Blocked (k h : Nat) := ∃ v ∈ Odd80.codes, ∃ H, ∀ x, SwitchParent x k k →
    x % 2^80 = v → (x+2^k) >>> (k-99) = h → ¬ SurvivesTo (x+2^k) H

theorem conflict {k h : Nat} (a : Blocked k h) (t : Target k h) : False := by
  obtain ⟨v,hv,H,ban⟩ := a
  obtain ⟨_,_,_,_,all⟩ := t
  obtain ⟨x,p,low,_,hi,live⟩ := all v hv
  exact ban x p low hi (live H)

def PhaseTest (p : Nat) := ∀ b, b%2=p → ∀ h ∈ s100, ∃ r,
    Blocked (b+8*r) h ∧ (p=0 → ∃ d, (d=2 ∨ d=4) ∧ Blocked (b+8*r+d) (iterR d h))

def Excludes (p : Nat) := ∀ y : Nat, y.log2%2=p → ¬ Immortal y

theorem phase_iff (p : Nat) : PhaseTest p ↔ Excludes p := by
  constructor
  · intro tests y par s
    let b := y.log2+5174
    have lo : y.log2+5174=b := rfl
    obtain ⟨r,ban,pair⟩ := tests b (by omega) _ (member s (by omega : y.log2+324≤b))
    let k := b+8*r
    have eq : headAt y k = headAt y b := repeatHead s (by omega) r
    have big : y.log2+5173≤k := by unfold k; omega
    have q : k%2=y.log2%2 := by unfold k; omega
    cases tick : readBit y (2*k-y.log2-6) with
    | true =>
      have t := realize s big q tick
      rw [eq] at t
      exact conflict ban t
    | false =>
      have even : p=0 := by
        by_cases e : p=0
        · exact e
        have w := odd_read (y := y) (h := 2*k-y.log2-6) (by omega) (s _)
        rw [tick] at w
        contradiction
      obtain ⟨d,step,ban'⟩ := pair even
      have positive : readBit y (2*(k+d)-y.log2-6) = true := by
        obtain ⟨a,c⟩ := after_zero s tick
        rcases step with rfl|rfl
        · rw [show 2*(k+2)-y.log2-6=2*k-y.log2-6+4 by omega]; exact a
        · rw [show 2*(k+4)-y.log2-6=2*k-y.log2-6+8 by omega]; exact c
      have t := realize s (by omega) (by omega) positive
      rw [advance (by omega : y.log2+324≤k),eq] at t
      exact conflict ban' t
  · intro ex b pb h _
    have blocked (k h : Nat) (par : k%2=p) : Blocked k h := by
      obtain ⟨H,st⟩ := stabilize (2^(k+1))
      refine ⟨593562502978903736287574,by decide +kernel,H,?_⟩
      intro x a _ _ surv
      have hi := (add_two_pow_mod_and_bits a.2.1).1
      have live := st _ hi surv
      have top := (Nat.log2_eq_iff (nonzero live)).mpr ⟨(by omega : 2^k ≤ x+2^k),hi⟩
      exact ex _ (by rw [top]; exact par) live
    exact ⟨0,blocked _ _ (by omega),fun _ => ⟨2,Or.inl rfl,blocked _ _ (by omega)⟩⟩

theorem mass_iff : PhaseTest 0 ∧ PhaseTest 1 ↔ MassDiverges := by
  rw [phase_iff,phase_iff,← finite_seeds_terminate_iff_mass_diverges]
  constructor
  · intro ex y
    apply Classical.byContradiction
    intro no
    have s : Immortal y := fun H => Classical.byContradiction (fun a => no ⟨H,a⟩)
    by_cases e : y.log2%2=0
    · exact ex.1 y e s
    · exact ex.2 y (by omega) s
  · intro kill
    have e (p : Nat) : Excludes p := by
      intro y _ s
      obtain ⟨H,a⟩ := kill y
      exact a (s H)
    exact ⟨e _,e _⟩

#print axioms phase_iff
#print axioms mass_iff
end Frame80
