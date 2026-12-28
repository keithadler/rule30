import ResetFork
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Adjacent MassFrontier
namespace MixedClock
set_option maxHeartbeats 1500000

theorem collide (N : Nat) (f : Nat → Nat) (h : ∀ i, i≤N → f i<N) :
    ∃ i j, i<j ∧ j≤N ∧ f i=f j := by
  induction N generalizing f with
  | zero => have := h 0 (by omega); omega
  | succ N ih =>
    by_cases hit : ∃ i, i≤N ∧ f i=f (N+1)
    · obtain ⟨i,l,e⟩ := hit
      exact ⟨i,N+1,by omega,by omega,e⟩
    let g := fun i => if f i=N then f (N+1) else f i
    have miss (i) (l : i≤N) : f i ≠ f (N+1) := fun e => hit ⟨i,l,e⟩
    have small (i) (l : i≤N) : g i<N := by
      have := miss i l
      have a := h i (by omega)
      have b := h (N+1) (by omega)
      unfold g; split <;> omega
    obtain ⟨i,j,lt,le,e⟩ := ih g small
    have := miss i (by omega)
    have := miss j le
    refine ⟨i,j,lt,by omega,?_⟩
    unfold g at e
    split at e <;> split at e <;> omega

def memory (y t : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2*memory y t n + (if gap y (atGap y t n)=6 then 0 else 1)

theorem memory_bound (y t n : Nat) : memory y t n<2^n := by
  induction n with
  | zero => simp [memory]
  | succ n ih => rw [memory,Nat.pow_succ]; split <;> omega

theorem memory_eq {y a b n : Nat} (e : memory y a n=memory y b n) : Same y a b n := by
  induction n with
  | zero => intro j h; omega
  | succ n ih =>
    rw [memory,memory] at e
    have l := sizeGap y (atGap y a n)
    have r := sizeGap y (atGap y b n)
    have both : memory y a n=memory y b n ∧ gap y (atGap y a n)=gap y (atGap y b n) := by
      split at e <;> split at e <;> omega
    intro j h
    by_cases eq : j=n
    · subst j; exact both.2
    exact ih both.1 j (by omega)

/-- The same n-gap history, starting in the same phase modulo p, has
both legal continuations. The bound applies to the later decision. -/
def Fork (y s p n B : Nat) := ∃ a b,
  s≤a ∧ a<b ∧ b-a≤10*(p*2^n) ∧ b%p=a%p ∧ readBit y a=false ∧ readBit y b=false ∧
  Same y a b n ∧ atGap y b n≤B ∧ gap y (atGap y a n) ≠ gap y (atGap y b n)

def limit (k s p n : Nat) := k+2*(s+9+10*(p*2^n))

theorem fork_window {y : Nat} (nz : y≠0) (s p n : Nat) (pos : 0<p)
    (live : SurvivesTo y (limit y.log2 s p n+11)) :
    Fork y s p n (limit y.log2 s p n) := by
  unfold limit at *
  let N := p*2^n
  obtain ⟨t,lo,hi,z⟩ := nearby s (survivesTo_mono (by omega) live)
  let f := fun i => memory y (atGap y t i) n*p + (atGap y t i)%p
  have small (i) (_ : i≤N) : f i<N := by
    have e := Nat.mul_le_mul_right p (memory_bound y (atGap y t i) n)
    rw [Nat.succ_mul,Nat.mul_comm (2^n)] at e
    have := Nat.mod_lt (atGap y t i) pos
    unfold f N
    omega
  obtain ⟨i,j,lt,le,eq⟩ := collide N f small
  let a := atGap y t i
  let b := atGap y t j
  change memory y a n*p + a%p = memory y b n*p + b%p at eq
  have em := congrArg (fun u => u/p) eq
  have decode (x z : Nat) : (x*p+z%p)/p=x := by
    rw [Nat.add_comm,Nat.mul_comm x p,Nat.add_mul_div_left _ _ pos,
        Nat.div_eq_of_lt (Nat.mod_lt _ pos),Nat.zero_add]
  change (memory y a n*p+a%p)/p=(memory y b n*p+b%p)/p at em
  rw [decode,decode] at em
  have phase : b%p=a%p := by rw [em] at eq; omega
  have ia : s≤a := by have := span y t i; unfold a; omega
  have ab : a<b := by
    have h := (span y a (j-i)).1
    unfold a at *
    rw [← joinGap,show i+(j-i)=j by omega] at h
    unfold b; omega
  have sep : b-a≤10*(p*2^n) := by
    have := span y t j
    have := span y t i
    unfold b a; unfold N at le; omega
  have high : b≤s+9+10*(p*2^n) := by
    have := span y t j
    unfold b; unfold N at le; omega
  have za : readBit y a=false := zeroAt z i (survivesTo_mono (by change a+11≤_; omega) live)
  have zb : readBit y b=false := zeroAt z j (survivesTo_mono (by change b+11≤_; omega) live)
  obtain ⟨m,e,cap,diff⟩ := splitGap nz ab za zb (survivesTo_mono (by omega) live)
  have mn : n≤m := Nat.le_of_not_gt fun h => diff (memory_eq em m h)
  let d := m-n
  have o := offset (show Same y a b d from fun j hj => e j (by unfold d at hj; omega))
  have l := span y a d
  have u : atGap y b d≤atGap y b m := by
    have h := (span y (atGap y b d) n).1
    rw [← joinGap y b d n,show d+n=m by unfold d; omega] at h
    omega
  refine ⟨atGap y a d,atGap y b d,by omega,by omega,by omega,?_,zeroAt za d
    (survivesTo_mono (by omega) live),zeroAt zb d (survivesTo_mono (by omega) live),?_,?_,?_⟩
  · have aa := Nat.add_sub_of_le (show a≤atGap y a d by omega)
    have bb : b+(atGap y a d-a)=atGap y b d := by omega
    rw [← bb,Nat.add_mod,phase,← Nat.add_mod,aa]
  · intro j hj
    rw [← joinGap y a d j,← joinGap y b d j]
    exact e _ (by unfold d; omega)
  · rw [← joinGap y b d n,show d+n=m by unfold d; omega]; omega
  · rw [← joinGap y a d n,← joinGap y b d n,show d+n=m by unfold d; omega]; exact diff
#print axioms fork_window
end MixedClock
