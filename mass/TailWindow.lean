import PairTest
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80
namespace Endpoint
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

/-- Compare two unequal widths using just the start of the later band. -/
def separated (bs : List Nat) (N k : Nat) : Bool :=
  bs.all fun a => bs.all fun b => (List.range N).all fun i =>
    (a >>> (16*(i+1))) % 2^k != b % 2^k

def ends := [EndpointBand.band[3]!,EndpointBand.band[8]!]

/-- The finite overlap check suffices at every distance. At greater
shifts the earlier row has only zeros left. -/
theorem all_shifts {bs : List Nat} {K k : Nat} (ok : separated bs K k=true)
    (nonzero : bs.all (fun a => decide (a<2^(16*(K+1)) ∧ a%2^k≠0))=true)
    (N : Nat) : separated bs N k=true := by
  apply List.all_eq_true.mpr
  intro a ha
  apply List.all_eq_true.mpr
  intro b hb
  apply List.all_eq_true.mpr
  intro i _
  by_cases l : i<K
  · exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok _ ha) _ hb)
      i (List.mem_range.mpr l)
  have small := (of_decide_eq_true (List.all_eq_true.mp nonzero _ ha)).1
  have nz := (of_decide_eq_true (List.all_eq_true.mp nonzero _ hb)).2
  have e : a >>> (16*(i+1))=0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by omega)))
  simp [e,Ne.symm nz]

theorem sep_deep (N : Nat) : separated deepTips N 8=true :=
  all_shifts (K:=120) (by decide +kernel) (by decide +kernel) N
theorem sep_ends (N : Nat) : separated ends N 10=true :=
  all_shifts (K:=237) (by decide +kernel) (by decide +kernel) N

theorem separate {bs : List Nat} {N k r i j a b L : Nat}
    (ok : separated bs N k=true) (lt : i<j) (hi : j≤N)
    (u : a >>> (r+16*i) ∈ bs) (v : b >>> (r+16*j) ∈ bs)
    (len : r+16*j+k≤L) : trace a L≠trace b L := by
  intro e
  have eq := (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mp e
  have f := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok _ u) _ v)
    (j-i-1) (List.mem_range.mpr (by omega))
  rw [← Nat.shiftRight_add,show r+16*i+16*(j-i-1+1)=r+16*j by omega] at f
  have bad : (a >>> (r+16*j))%2^k = (b >>> (r+16*j))%2^k := by
    apply Nat.eq_of_testBit_eq
    intro z
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_shiftRight]
    by_cases h : z<k
    · have m := congrArg (fun x => x.testBit (r+16*j+z)) eq
      simp only [Nat.testBit_mod_two_pow,decide_eq_true (by omega : r+16*j+z<L),Bool.true_and] at m
      rw [m]
    simp [h]
  simp [bad] at f

/-- N proposed words cannot cover N+1 adjacent positions in one residue. -/
theorem outside {bs : List Nat} {N K k r L : Nat} (ok : separated bs K k=true)
    (hi : N≤K) (len : r+16*N+k≤L) (menu : Nat → Word) :
    ∃ i, i≤N ∧ ∀ x : Nat, x >>> (r+16*i)∈bs → ∀ z<N, trace x L≠menu z := by
  apply Classical.byContradiction
  intro no
  have hit : ∀ i, ∃ z, i≤N → z<N ∧ ∃ x : Nat, x >>> (r+16*i)∈bs ∧ trace x L=menu z := by
    intro i
    by_cases h : i≤N
    · apply Classical.byContradiction
      intro miss
      exact no ⟨i,h,fun x hx z hz e => miss ⟨z,fun _ => ⟨hz,x,hx,e⟩⟩⟩
    exact ⟨0,fun a => False.elim (h a)⟩
  let f := fun i => Classical.choose (hit i)
  have spec := fun i => Classical.choose_spec (hit i)
  obtain ⟨i,j,l,h,e⟩ := MixedClock.collide N f (fun i a => (spec i a).1)
  obtain ⟨x,hx,ex⟩ := (spec i (by omega)).2
  obtain ⟨y,hy,ey⟩ := (spec j h).2
  exact separate ok l (by omega) hx hy (by omega) (ex.trans ((congrArg menu e).trans ey.symm))

/-- For any N proposed continuations following a prescribed second word,
one width excludes them all, simultaneously for both tips. -/
theorem excludes_menu {N Q : Nat} (lo : 293≤Q)
    (v : Word) (tail : Nat → Word) :
    ∃ i, i≤N ∧ ∀ b Y, Locked (Q+16*i) b Y → trace Y 158=v →
      ∀ z<N, trace (iter F 158 Y) (Q+16*N-285)≠tail z := by
  obtain ⟨i,h,miss⟩ := outside (N:=N) (r:=Q-135) (L:=158+(Q+16*N-285))
    (sep_deep N) (Nat.le_refl _) (by omega) (fun z => v ++ tail z)
  refine ⟨i,h,?_⟩
  intro b Y k t z hz e
  apply miss Y (by rw [show Q-135+16*i=Q+16*i-135 by omega]; exact k.2) z hz
  rw [trace_add,t,e]
#print axioms excludes_menu
end Endpoint
