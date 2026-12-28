import History44
import SwitchRepair
open Ruliology.CellularAutomata
open Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge Rule30LateTwins Adjacent
namespace MassFrontier

def block6 : List Bool := [false,true,true,true,true,true]
def block10 : List Bool := [false,true,true,true,true,true,true,true,true,true]
def past (b : List Bool) := block10 ++ block6 ++ b

inductive Blocks : List Bool → Prop
  | empty : Blocks []
  | six {w} : Blocks w → Blocks (block6 ++ w)
  | ten {w} : Blocks w → Blocks (block10 ++ w)

private theorem glue (w : List Bool) (choice : Blocks w)
    (v : List Bool) (ok : accept v = true) (ne : v ≠ []) :
    accept (w ++ v) = true ∧ w ++ v ≠ [] := by
  induction choice with
  | empty => exact ⟨ok,ne⟩
  | @six w _ ih =>
    rw [List.append_assoc]
    generalize w ++ v = z at ih ⊢
    cases z with
    | nil => exact False.elim (ih.2 rfl)
    | cons a z =>
      cases a
      · exact ⟨ih.1,by simp [block6]⟩
      · simp [accept] at ih
  | @ten w _ ih =>
    rw [List.append_assoc]
    generalize w ++ v = z at ih ⊢
    cases z with
    | nil => exact False.elim (ih.2 rfl)
    | cons a z =>
      cases a
      · exact ⟨ih.1,by simp [block10]⟩
      · simp [accept] at ih

private theorem extend {x d : Nat} {b : List Bool} (choice : Blocks b)
    (tr : trace x d = past b) (live : Immortal (iter F d x)) : Immortal x := by
  intro h
  apply survivesTo_mono (show h ≤ d+(h+1) by omega)
  unfold SurvivesTo
  rw [trace_add,tr]
  unfold past
  rw [List.append_assoc block10 block6]
  exact (glue _ (.ten (.six choice)) _ (live _) (by simp [trace])).1

def Candidate (z k : Nat) :=
  Top z k ∧ z.testBit (k-1) = true ∧ z.testBit (k-2) = false ∧
    z % 65536 = 33110 ∧ Immortal z

/-- Prefix the same reset row by either of two histories. Padding before
the desired history keeps at least two genuine forward steps at the head. -/
theorem prepend {y t : Nat} (nz : y ≠ 0) (late : 1921 ≤ t)
    (live : Immortal (iter F t y)) (b : List Bool) (choice : Blocks b)
    (d : Nat) (len : (past b).length = d) (bounds : 16 ≤ d ∧ d ≤ 42) :
    ∃ z, Candidate z (y.log2+t-d) ∧ iter F d z = iter F t y ∧ trace z d = past b := by
  let m := 44-d
  have pad : 2 ≤ m ∧ m+d = 44 := by unfold m; omega
  obtain ⟨u,tr,eq⟩ := History.histories44 nz late (List.replicate m false ++ past b)
    (by rw [List.length_append,List.length_replicate,len]; exact pad.2)
  rw [← pad.2,trace_add] at tr
  have hist : trace (iter F m u) d = past b :=
    List.append_inj_right tr (by rw [trace_length,List.length_replicate])
  have code : iter F m u % 65536 = 33110 := by
    have p := trace_take (iter F m u) 16 d bounds.1
    rw [hist] at p
    have same : trace (iter F m u) 16 = trace 33110 16 := by
      rw [← p]
      rfl
    exact (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mp same
  have nzU : u ≠ 0 := by
    intro zero
    have z (n : Nat) : iter F n 0 = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [iter,ih]; rfl
    rw [zero,z] at code
    contradiction
  have top := Top_iter (top_log2 nz) t
  rw [← eq] at top
  have size := Top_unique (Top_iter (top_log2 nzU) 44) top
  rw [← pad.2,iter_F_add] at eq
  refine ⟨iter F m u,⟨?_,?_,?_,code,extend choice hist (eq.symm ▸ live)⟩,eq,hist⟩
  · rw [show y.log2+t-d = u.log2+m by omega]
    exact Top_iter (top_log2 nzU) m
  · have h := second nzU (m-1)
    rw [show m-1+1=m by omega,show u.log2+(m-1)=y.log2+t-d-1 by omega] at h
    exact h
  · have h := third nzU (m-2)
    rw [show m-2+2=m by omega,show u.log2+(m-2)=y.log2+t-d-2 by omega] at h
    exact h

private theorem no_four {z : Nat} (live : Immortal z) (j : Nat)
    (zero : readBit z j = false) : readBit z (j+4) = true := by
  have even : j%2 = 0 := by
    by_cases a : j%2 = 0
    · exact a
    have e := odd_read (h := j) (by omega) (live _)
    rw [zero] at e
    contradiction
  have good : SurvivesTo (iter F j z) 5 := by
    have e := survivesTo_shift_at_even_zero z (j/2) 5 (live _)
    rw [show 2*(j/2)=j by omega] at e
    exact (e zero).1
  have law : ∀ a b c d i : Bool,
      accept [a,b,c,d,i] = true → i = true := by decide +kernel
  unfold readBit
  rw [iter_F_add]
  let u := iter F j z
  exact law (readBit u 0) (readBit u 1) (readBit u 2) (readBit u 3)
    (readBit u 4) good

def ForcedAt (k : Nat) := ∃ x, SwitchParent x k k ∧ Immortal (x+2^k)

theorem parent_of_bit {z k : Nat} (big : 16 ≤ k) (cand : Candidate z k)
    (one : readBit z (k-6) = true) :
    ∃ x, SwitchParent x k k ∧ Immortal (x+2^k) ∧ z = x+2^k := by
  obtain ⟨top,a,b,c,perm⟩ := cand
  have nz : z ≠ 0 := by omega
  have size := Top_unique (top_log2 nz) top
  have hi : z < 2^(k+1) := (Nat.log2_lt nz).mp (by omega)
  let x := z % 2^k
  have lt : x < 2^k := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have eq : z = x+2^k := split_top hi top.1
  have low : x % 65536 = 33110 := by
    change z % 2^k % 2^16 = 33110
    rw [Nat.mod_mod_of_dvd z (Nat.pow_dvd_pow 2 big)]
    exact c
  have alive : SurvivesTo x k := (survivesTo_mod_pow2 z k).mpr (perm k)
  have full : Immortal (x+2^k) := eq ▸ perm
  have dead : ¬ SurvivesTo x (k+1) := by
    rw [drop_bit (by omega) lt (full _),← eq,one]
    decide
  exact ⟨x,⟨big,lt,by simp [x,Nat.testBit_mod_two_pow,show k-1 < k by omega,a],
    by simp [x,Nat.testBit_mod_two_pow,show k-2 < k by omega,b],low,by omega,alive,dead,
    (eligible_iff (by omega) lt (by omega) alive dead).mpr ⟨full _,Or.inr (full _)⟩⟩,full,eq⟩


theorem forced_of_bit {z k : Nat} (big : 16 ≤ k) (cand : Candidate z k)
    (one : readBit z (k-6) = true) : ForcedAt k := by
  obtain ⟨x,p,h,_⟩ := parent_of_bit big cand one
  exact ⟨x,p,h⟩

private theorem fill (d : Nat) (even : d%2 = 0) (lo : 32 ≤ d) (hi : d ≤ 42) :
    ∃ b, Blocks b ∧ (past b).length = d := by
  have h : d=32 ∨ d=34 ∨ d=36 ∨ d=38 ∨ d=40 ∨ d=42 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,.six (.ten .empty),rfl⟩
  · exact ⟨_,.six (.six (.six .empty)),rfl⟩
  · exact ⟨_,.ten (.ten .empty),rfl⟩
  · exact ⟨_,.six (.six (.ten .empty)),rfl⟩
  · exact ⟨_,.six (.six (.six (.six .empty))),rfl⟩
  · exact ⟨_,.ten (.ten (.six .empty)),rfl⟩

theorem meeting_at_read {y : Nat} (perm : Immortal y) (k : Nat)
    (big : y.log2+1921 ≤ k) (par : k%2 = y.log2%2)
    (mark : readBit y (2*k-y.log2-6) = true) :
    ∃ x, SwitchParent x k k ∧ Immortal (x+2^k) ∧
      ∀ m, k+42 ≤ m → iter F (m-k) (x+2^k) = iter F (m-y.log2) y := by
  let r := (k+34-y.log2)/2
  obtain ⟨a,ha,reset,_⟩ := survivesTo_exists_reset_in_five_even_steps y r 1
    (by decide) (perm _)
  let t := 2*(r+a)
  let d := 34+2*a
  have eq : y.log2+t = k+d := by unfold t r d; omega
  have bounds : 34 ≤ d ∧ d ≤ 42 ∧ d%2=0 := by unfold d; omega
  have live : Immortal (iter F t y) :=
    fun h => (survivesTo_shift_at_even_zero y (r+a) h (perm _) reset).1
  obtain ⟨b,good,len⟩ := fill d bounds.2.2 (by omega) bounds.2.1
  obtain ⟨u,cu,eu,_⟩ := prepend (nonzero perm) (by omega) live b good d len (by omega)
  rw [show y.log2+t-d = k by omega] at cu
  have bit : readBit u (k-6) = true := by
    unfold readBit
    rw [show k-6 = d+(k-6-d) by omega,iter_F_add,eu,← iter_F_add,
      show t+(k-6-d) = 2*k-y.log2-6 by omega]
    exact mark
  obtain ⟨x,p,live',rfl⟩ := parent_of_bit (by omega) cu bit
  refine ⟨x,p,live',fun m le => ?_⟩
  rw [show m-k=d+(m-k-d) by omega,iter_F_add,eu,← iter_F_add,
    show t+(m-k-d)=m-y.log2 by omega]

theorem forced_at_read {y : Nat} (perm : Immortal y) (k : Nat)
    (big : y.log2+1921 ≤ k) (par : k%2 = y.log2%2)
    (mark : readBit y (2*k-y.log2-6) = true) :
    ForcedAt k := by
  obtain ⟨x,p,s,_⟩ := meeting_at_read perm k big par mark
  exact ⟨x,p,s⟩

/-- For any sufficiently late width of the orbit's parity, one of
that width and the next width of the same parity is forced. -/
theorem forced_pair {y : Nat} (perm : Immortal y) (k : Nat)
    (big : y.log2+1921 ≤ k) (par : k%2 = y.log2%2) :
    ForcedAt k ∨ ForcedAt (k+2) := by
  cases bit : readBit y (2*k-y.log2-6) with
  | true => exact Or.inl (forced_at_read perm k big par bit)
  | false =>
    right
    apply forced_at_read perm _ (by omega) (by omega)
    rw [show 2*(k+2)-y.log2-6 = 2*k-y.log2-6+4 by omega]
    exact no_four perm _ bit

theorem dense_forced {y : Nat} (perm : Immortal y) (L : Nat)
    (big : y.log2+1921 ≤ L) : ∃ k, L ≤ k ∧ k < L+4 ∧ ForcedAt k := by
  let k := if L%2 = y.log2%2 then L else L+1
  have span : L ≤ k ∧ k ≤ L+1 ∧ k%2 = y.log2%2 := by unfold k; split <;> omega
  rcases forced_pair perm k (by omega) span.2.2 with h|h <;>
    exact ⟨_,by omega,by omega,h⟩

theorem gap_iff_mass : (∀ N, ∃ L, N ≤ L ∧ ∀ k, L ≤ k → k < L+4 → ¬ ForcedAt k) ↔
    MassDiverges := by
  rw [← finite_seeds_terminate_iff_mass_diverges]
  constructor
  · intro gaps y
    apply Classical.byContradiction
    intro no
    have perm : Immortal y := fun h => Classical.byContradiction (fun bad => no ⟨h,bad⟩)
    obtain ⟨L,le,clear⟩ := gaps (y.log2+1921)
    obtain ⟨k,lo,hi,bad⟩ := dense_forced perm L le
    exact clear k lo hi bad
  · intro term N
    refine ⟨N,by omega,?_⟩
    rintro k _ _ ⟨x,_,perm⟩
    obtain ⟨H,dead⟩ := term (x+2^k)
    exact dead (perm H)

#print axioms forced_pair
#print axioms dense_forced
#print axioms gap_iff_mass
end MassFrontier
