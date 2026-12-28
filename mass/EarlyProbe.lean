import EvenCap
import OriginLeader
open Ruliology.CellularAutomata
open Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge MassFrontier Adjacent
namespace FiniteTransfer

/-- The original finite row is used even when the sample is earlier
than the common endpoint. -/
def Source (n H j u y : Nat) :=
  y ≠ 0 ∧ y.log2 = j ∧ SurvivesTo y (n+42-j+H) ∧ iter F (n+42-j) y = u

theorem source_exists {n H j u : Nat} (a : Arrives n H u j) :
    ∃ y, Source n H j u y := by
  obtain ⟨x,small,_,_,_,_,_,_,s,e⟩ := a
  have nz : x+2^j ≠ 0 := by have := Nat.pow_pos (n := j) (by decide : 0 < 2); omega
  exact ⟨_,nz,(Nat.log2_eq_iff nz).mpr
    ⟨by omega,(add_two_pow_mod_and_bits small).1⟩,s,e⟩

def align (b j : Nat) := b + (if b%2 = j%2 then 0 else 1)
def selectWidth (b j y : Nat) :=
  let k := align b j
  if readBit y (2*k-j-6) then k else k+2

theorem selected {n H j u y b : Nat} (long : n ≤ H) (src : Source n H j u y)
    (far : j+1887 ≤ b) (room : b+3<n) :
    Arrives n H u (selectWidth b j y) := by
  obtain ⟨nz,size,s,eq⟩ := src
  let k := align b j
  have pos : b ≤ k ∧ k ≤ b+1 ∧ k%2=j%2 := by unfold k align; split <;> omega
  change Arrives n H u (if readBit y (2*k-j-6) then k else k+2)
  cases tick : readBit y (2*k-j-6) with
  | true =>
    change Arrives n H u k
    exact transfer_seed long nz size s eq (by omega : j+1887 ≤ k) (by omega) pos.2.2 tick
  | false =>
    let t := 2*k-j-6
    have even : t%2=0 := by
      by_cases a : t%2=0
      · exact a
      have h := odd_read (h := t) (by omega)
        (survivesTo_mono (by unfold t; omega) s)
      exact False.elim (by change readBit y t = false at tick; rw [tick] at h; contradiction)
    have ok := survivesTo_shift_at_even_zero y (t/2) 5
      (survivesTo_mono (by unfold t; omega) s)
    rw [show 2*(t/2)=t by omega] at ok
    have law : ∀ a b c d e : Bool, accept [a,b,c,d,e] = true → e = true := by decide
    let v := iter F t y
    have mark : readBit v 4 = true :=
      law (readBit v 0) (readBit v 1) (readBit v 2) (readBit v 3) (readBit v 4) (ok tick).1
    change Arrives n H u (k+2)
    apply transfer_seed long nz size s eq (by omega) (by omega) (by omega)
    unfold readBit
    rw [show 2*(k+2)-j-6=t+4 by unfold t; omega,iter_F_add]
    exact mark

/-- Only the smallest width, smallest associated endpoint, and one
finite history realizing it need be examined. -/
def MissAt (n H b : Nat) :=
  ∀ j u, First n H j u → ∃ y, Source n H j u y ∧ ¬ Arrives n H u (selectWidth b j y)

theorem exclusion {n H b : Nat} (long : n ≤ H) (room : b+3<n)
    (miss : MissAt n H b) {l v : Nat} (entry : Entry n H l v) : b < l+1887 := by
  obtain ⟨j,u,a⟩ := first_exists (n := n) (H := H) ⟨l,v,entry⟩
  obtain ⟨y,src,no⟩ := miss j u a
  have le := a.2.1 l v entry
  exact Nat.lt_of_not_ge (fun h => no (selected long src (by omega) room))

theorem cap_at {n H b : Nat} (large : 10 ≤ n) (long : n ≤ H) (room : b+3<n)
    (miss : MissAt n H b) (v : Nat) (sz : v < 2^(n+43)) :
    2*loadAt n H v + b ≤ n+1887 := by
  have cap := load_cap (n := n) (H := H) (u := v) (b := b-1886)
    (by omega) (by omega) (by
      intro l h e
      have z := exclusion long room miss (l := l) (v := v) ⟨by omega,sz,e⟩
      omega)
  omega

theorem third {n H : Nat} (large : 2840 ≤ n) (long : n ≤ H)
    (miss : MissAt n H ((n+2)/3+1887)) (v : Nat) (sz : v < 2^(n+43)) :
    3*loadAt n H v ≤ n := by
  have := cap_at (by omega) long (by omega) miss v sz
  omega

theorem even_third {n H : Nat} (large : 5000 ≤ n) (long : n ≤ H)
    (miss : MissAt n H ((7*n+296)/30+1886)) (v : Nat) (sz : v < 2^(n+43))
    (lane : Lane n H v 0) : 3*loadAt n H v ≤ n := by
  apply Nat.le_of_not_gt
  intro excess
  obtain ⟨k,small,a⟩ := early_excess (by omega) long lane excess
  have e := exclusion long (by omega) miss (l := k) (v := v) ⟨by omega,sz,a⟩
  omega

/-- There is no required relation between the growth of b and n
apart from room for the selected width. -/
theorem adaptive_iff : MassDiverges ↔
    ∀ B, ∃ n H b, B ≤ b ∧ b+3<n ∧ n ≤ H ∧ MissAt n H b := by
  constructor
  · intro md B
    let n := B+4
    obtain ⟨H,kill⟩ := md (n+1)
    refine ⟨n,n+H,B,by omega,by unfold n; omega,by omega,?_⟩
    rintro j u ⟨⟨lt,_,x,small,_,_,_,_,_,_,s,_⟩,_⟩
    have bound (a : Nat) : popcount ((x+2^j) % 2^a) ≤ a := by
      induction a with
      | zero => simp [Nat.mod_one,popcount_zero]
      | succ a ih => rw [popcount_mod_pow2_succ]; split <;> omega
    have wt := bound (j+1)
    rw [Nat.mod_eq_of_lt (add_two_pow_mod_and_bits small).1] at wt
    exact False.elim (kill _ (by omega) (survivesTo_mono (by omega) s))
  · intro tests
    apply finite_seeds_terminate_iff_mass_diverges.mp
    intro y
    apply Classical.byContradiction
    intro no
    have perm : Immortal y := fun h => Classical.byContradiction (fun bad => no ⟨h,bad⟩)
    obtain ⟨k,_,_,x,p,s⟩ := dense_forced perm (y.log2+1921) (Nat.le_refl _)
    obtain ⟨n,H,b,le,room,long,miss⟩ := tests (k+1887)
    let v := iter F (n+42-k) (x+2^k)
    have nz : x+2^k ≠ 0 := nonzero s
    have size : (x+2^k).log2 = k :=
      (Nat.log2_eq_iff nz).mpr ⟨by omega,(add_two_pow_mod_and_bits p.2.1).1⟩
    have top := (Rule30PeriodTwoWidth13.iter_top _ nz (n+42-k)).1
    rw [size,show k+(n+42-k)=n+42 by omega] at top
    obtain ⟨big,small,a,c,low,_,prev,dead,_⟩ := p
    have e : Entry n H k v := ⟨by omega,top,x,small,big,a,c,low,prev,dead,s _,rfl⟩
    exact Nat.not_lt_of_ge le (exclusion long room miss e)

#print axioms selected
#print axioms third
#print axioms even_third
#print axioms adaptive_iff
end FiniteTransfer
