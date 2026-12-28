import GapMemory
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Adjacent MassFrontier
namespace MixedClock

theorem reading (y t i : Nat) : readBit (iter F t y) i=readBit y (t+i) := by
  unfold readBit; rw [iter_F_add]

theorem agreement {y a b n : Nat} (live : Immortal y) (za : readBit y a=false)
    (zb : readBit y b=false) (e : Same y a b n) :
    ∀ i, i<atGap y a n-a+6 → readBit y (a+i)=readBit y (b+i) := by
  induction n with
  | zero =>
    intro i hi
    simp only [atGap,Nat.sub_self,Nat.zero_add] at hi
    have := sizeGap y a
    have := sizeGap y b
    rw [gap_spec (live _) za i (by omega),gap_spec (live _) zb i (by omega),
      decide_eq_decide]
    omega
  | succ n ih =>
    have prev : Same y a b n := fun j h => e j (by omega)
    intro i hi
    by_cases l : i<atGap y a n-a+6
    · exact ih prev i l
    have o := offset prev
    have sa := span y a n
    have ga := e n (by omega)
    rw [atGap,advance] at hi
    by_cases last : a+i<atGap y a n+gap y (atGap y a n)
    · let r := a+i-atGap y a n
      rw [show a+i=atGap y a n+r by unfold r; omega,
        show b+i=atGap y b n+r by unfold r; omega,
        gap_spec (live _) (zeroAt za n (live _)) r (by unfold r; omega),
        gap_spec (live _) (zeroAt zb n (live _)) r (by unfold r; omega),ga]
    let r := a+i-atGap y a (n+1)
    have f := offset e
    have lt : r<6 := by unfold r; rw [atGap,advance]; omega
    have := sizeGap y (atGap y a (n+1))
    have := sizeGap y (atGap y b (n+1))
    rw [show a+i=atGap y a (n+1)+r by unfold r; rw [atGap,advance]; omega,
        show b+i=atGap y b (n+1)+r by unfold r; have q : atGap y a (n+1)=atGap y a n+gap y (atGap y a n) := rfl; omega,
        gap_spec (live _) (zeroAt za (n+1) (live _)) r (by omega),
        gap_spec (live _) (zeroAt zb (n+1) (live _)) r (by omega),decide_eq_decide]
    omega

def SplitAt (x z r : Nat) := x%2^r=z%2^r ∧ x.testBit r ≠ z.testBit r

theorem spatial {x z r : Nat} (e : trace x r=trace z r) (ne : readBit x r ≠ readBit z r) :
    SplitAt x z r := by
  have low := (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mp e
  refine ⟨low,?_⟩
  intro same
  have eq : x%2^(r+1)=z%2^(r+1) := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases lt : i<r
    · have h := congrArg (fun u : Nat => u.testBit i) low
      simp only [Nat.testBit_mod_two_pow,decide_eq_true lt,Bool.true_and] at h
      simp only [Nat.testBit_mod_two_pow,h]
    by_cases a : i=r
    · subst i; simp [Nat.testBit_mod_two_pow,same]
    simp [Nat.testBit_mod_two_pow,show ¬i<r+1 by omega]
  exact ne (Repeat84.read_congr eq r (by omega))

theorem split_suffix {y a b n x z d : Nat} (live : Immortal y) (za : readBit y a=false)
    (zb : readBit y b=false) (e : Same y a b n)
    (ne : gap y (atGap y a n) ≠ gap y (atGap y b n))
    (pre : trace x d=trace z d) (mx : iter F d x=iter F a y)
    (mz : iter F d z=iter F b y) : SplitAt x z (d+(atGap y a n-a+6)) := by
  apply spatial
  · rw [trace_add x d,trace_add z d,pre,mx,mz]
    congr 1
    apply List.ext_getElem
    · simp [trace_length]
    intro i hi _
    rw [trace_length] at hi
    rw [trace_getElem _ _ _ hi,trace_getElem _ _ _ hi]
    exact (reading _ _ _).trans ((agreement live za zb e i hi).trans (reading _ _ _).symm)
  · rw [← reading,← reading z,mx,mz,reading,reading]
    have := offset e
    have := span y a n
    rw [show a+(atGap y a n-a+6)=atGap y a n+6 by omega,
        show b+(atGap y a n-a+6)=atGap y b n+6 by omega]
    intro eq
    apply ne
    unfold gap
    rw [eq]
end MixedClock
