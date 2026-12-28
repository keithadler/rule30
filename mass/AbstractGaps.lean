import DenseOnly
open Ruliology.CellularAutomata Rule30RepeatRecurrence Rule30MaskedPacking
open GapBalance FactorGrowth
namespace AbstractGaps
set_option maxHeartbeats 6000000

/-- Thue–Morse clock. This construction concerns abstract gap words only. -/
def tm (n : Nat) : Bool :=
  if n=0 then false else if n%2=0 then tm (n/2) else !(tm (n/2))
termination_by n
decreasing_by all_goals omega

theorem even (n : Nat) : tm (2*n)=tm n := by
  by_cases z : n=0
  · subst n;rfl
  rw [tm,ite_eq_right (by omega : 2*n≠0),ite_eq_left (by omega : 2*n%2=0),
    show 2*n/2=n by omega]

theorem odd (n : Nat) : tm (2*n+1)= !(tm n) := by
  rw [tm,ite_eq_right (by omega : 2*n+1≠0),ite_eq_right (by omega : ¬(2*n+1)%2=0),
    show (2*n+1)/2=n by omega]

theorem alt (n : Nat) (e : n%2=0) : tm (n+1)= !(tm n) := by
  rw [show n=2*(n/2) by omega,odd,even]

theorem no_overlap (i d : Nat) (pos : 0<d) :
    ¬∀ k, k≤d → tm (i+k)=tm (i+d+k) := by
  induction d using Nat.strongRecOn generalizing i with
  | ind d ih =>
    intro eq
    by_cases e : d%2=0
    · apply ih (d/2) (by omega) (i/2) (by omega)
      intro k l
      have p := eq (2*k) (by omega)
      by_cases a : i%2=0
      · rwa [show i+2*k=2*(i/2+k) by omega,
          show i+d+2*k=2*(i/2+d/2+k) by omega,even,even] at p
      rw [show i+2*k=2*(i/2+k)+1 by omega,
          show i+d+2*k=2*(i/2+d/2+k)+1 by omega,odd,odd] at p
      have h := congrArg Bool.not p
      simpa only [Bool.not_not] using h
    have step (k : Nat) (l : k<d) : tm (i+(k+1))= !(tm (i+k)) := by
      by_cases a : (i+k)%2=0
      · rw [← Nat.add_assoc];exact alt _ a
      rw [eq (k+1) l,eq k (by omega),← Nat.add_assoc]
      exact alt _ (by omega)
    have loop (k : Nat) (l : 2*k≤d) : tm (i+2*k)=tm i := by
      induction k with
      | zero => rfl
      | succ k h =>
        rw [show 2*(k+1)=2*k+1+1 by omega,step _ (by omega),step _ (by omega),
          Bool.not_not,h (by omega)]
    have a := step (2*(d/2)) (by omega)
    rw [loop _ (by omega),show 2*(d/2)+1=d by omega] at a
    have b := eq 0 (by omega)
    simp only [Nat.add_zero] at b
    rw [← b] at a
    cases x : tm i <;> rw [x] at a <;> contradiction

def payload (k : Nat) := if k=0 ∨ k.log2%2=1 then 1 else 0

/-- 00011, a complementary pair, 1, then four copies of XX1. -/
def word (n : Nat) : Nat :=
  let r := n%20
  if r<3 then 0 else if r=5 then (tm (n/20)).toNat
  else if r=6 then (!tm (n/20)).toNat
  else if 8≤r ∧ r%3≠1 then payload (n/20) else 1

theorem binary (n : Nat) : word n≤1 := by
  unfold word payload;dsimp only
  have := Bool.toNat_le (tm (n/20))
  have := Bool.toNat_le (!(tm (n/20)))
  split <;> first | omega | skip
  split <;> first | omega | skip
  split <;> first | omega | skip
  split <;> first | omega | skip
  split <;> omega

theorem zero (n : Nat) (h : n%20<3) : word n=0 := by simp [word,h]

theorem triple (n : Nat) (x : word n=0) (y : word (n+1)=0) (z : word (n+2)=0) :
    n%20=0 := by
  have one (i : Nat) (h : word i=0) :
      i%20<3 ∨ i%20=5 ∨ i%20=6 ∨ (8≤i%20 ∧ (i%20)%3≠1) := by
    unfold word at h
    dsimp only at h
    split at h <;> first | omega | skip
    split at h <;> first | omega | skip
    split at h <;> first | omega | skip
    split at h <;> omega
  let P := fun i : Nat => i%20<3 ∨ i%20=5 ∨ i%20=6 ∨ (8≤i%20 ∧ (i%20)%3≠1)
  have check : ∀ i : Fin 20, P i.val → P (i.val+1) → P (i.val+2) → i.val=0 := by
    unfold P;decide
  apply check ⟨n%20,by omega⟩
  · simpa only [P,Nat.mod_mod] using one n x
  · simpa only [P,Nat.mod_add_mod] using one (n+1) y
  · simpa only [P,Nat.mod_add_mod] using one (n+2) z
theorem read_tm (n : Nat) : word (20*n+5)=(tm n).toNat := by
  simp [word,show (20*n+5)%20=5 by omega,show (20*n+5)/20=n by omega]

theorem bound (t : Nat) : Bound (fun i => word (t+i)) 25 := by
  intro i j n lt eq
  apply Nat.le_of_not_gt
  intro bad
  let a := (t+i+19)/20
  let r := 20*a-(t+i)
  have h : t+i+r=20*a ∧ r≤19 := by unfold r a;omega
  have get (k : Nat) (l : k<n) : word (t+i+k)=word (t+j+k) := by
    rw [Nat.add_assoc,Nat.add_assoc];exact eq k l
  have e : (t+j+r)%20=0 := by
    apply triple
    · rw [← get _ (by omega)];apply zero;omega
    · rw [Nat.add_assoc,← get _ (by omega)];apply zero;omega
    · rw [Nat.add_assoc,← get _ (by omega)];apply zero;omega
  let d := (j-i)/20
  have m : 0<d ∧ t+j+r=20*(a+d) := by unfold d;omega
  apply no_overlap a d m.1
  intro k hk
  have p := get (r+20*k+5) (by omega)
  rw [show t+i+(r+20*k+5)=20*(a+k)+5 by omega,
      show t+j+(r+20*k+5)=20*(a+d+k)+5 by omega,read_tm,read_tm] at p
  cases x : tm (a+k) <;> cases y : tm (a+d+k) <;> simp_all only [Bool.toNat_false,
    Bool.toNat_true,Nat.zero_ne_one,Nat.one_ne_zero]

theorem dense (t s : Nat) (l : 4≤s) :
    Rich (fun i => word (t+i)) (1301*s) (600*s) (651*s-50) := by
  obtain ⟨u,h,d⟩ := packing (bound t) (600*s)
  exact ⟨u,fun i hi => Nat.le_trans (h i (by omega)) (by omega),
    fun i j lt hj => d i j lt (by omega)⟩
end AbstractGaps
