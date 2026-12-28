import FrameTests
open Ruliology.CellularAutomata Rule30ZeroBoundary Rule30ZeroBoundary.IntegerForm
open Rule30ZeroCoastBridge Rule30PackedReconstruction MassFrontier
namespace ParallelTrace

/-- Store each trace in a separate interval of H bits. The second
number marks the start of each interval. -/
def bundle (H : Nat) : List (List Bool) → Nat × Nat
  | [] => (0,0)
  | w::ws =>
    let r := bundle H ws
    ((pack w % 2^H) ||| (r.1 <<< H), 1 ||| (r.2 <<< H))

theorem locate {H y : Nat} {ws : List (List Bool)} (mem : trace y H ∈ ws) :
    ∃ o, (bundle H ws).2.testBit o=true ∧
      ∀ t, t<H → (bundle H ws).1.testBit (o+t) = zrow (rowOfNat y) t 1 := by
  induction ws with
  | nil => simp at mem
  | cons w ws ih =>
    rw [bundle]
    rcases List.mem_cons.mp mem with rfl|later
    · refine ⟨0,by simp,?_⟩
      intro t ht
      simp only [Nat.zero_add,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,
        decide_eq_true ht,decide_eq_false (show ¬t≥H by omega),Bool.true_and,
        Bool.false_and,Bool.or_false]
      exact (packed_bit _ t (by rw [trace_length]; exact ht)).trans
        ((trace_getElem y H t ht).trans (zrow_rowOfNat_col1 y t).symm)
    obtain ⟨o,a,b⟩ := ih later
    refine ⟨H+o,by simp [Nat.testBit_or,Nat.testBit_shiftLeft,a],?_⟩
    intro t ht
    simp only [Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,
      decide_eq_false (show ¬H+o+t<H by omega),decide_eq_true (show H+o+t≥H by omega),
      Bool.false_and,Bool.false_or,Bool.true_and,show H+o+t-H=o+t by omega,b t ht]

def cols : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n+1, a, b => b :: cols n b ((b >>> 1) ^^^ (b ||| a))

theorem length_cols (n a b : Nat) : (cols n a b).length=n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp [cols,ih]

theorem at_col (n a b i : Nat) (lt : i<n) :
    (cols n a b)[i]'(by rw [length_cols]; exact lt) = (advance i a b).2 := by
  induction i generalizing n a b with
  | zero => cases n with
    | zero => omega
    | succ => rfl
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n => simp only [cols,List.getElem_cons_succ,advance_succ]; exact ih _ _ _ (by omega)

theorem shifted (i a b o : Nat) :
    (advance i a b).2 >>> o = (advance i (a >>> o) (b >>> o)).2 := by
  induction i generalizing a b with
  | zero => rfl
  | succ i ih =>
    rw [advance_succ,advance_succ,ih]
    congr 2
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_shiftRight,Nat.testBit_xor,Nat.testBit_or,
      show 1+(o+j)=o+(1+j) by omega]

/-- No information from a neighboring interval can affect the first
H reconstructed bits at a marked offset. -/
theorem reconstruction {H y B o : Nat}
    (bits : ∀ t, t<H → B.testBit (o+t) = zrow (rowOfNat y) t 1)
    (i : Nat) (lt : i<H) :
    ((cols H 0 B)[i]'(by rw [length_cols]; exact lt)).testBit o = y.testBit i := by
  have hb : ∀ t, t<H → (B >>> o).testBit t = zrow (rowOfNat y) t 1 := by
    intro t ht
    rw [Nat.testBit_shiftRight,bits t ht]
  have h := (packed_sound _ _ _ hb i 0 (by omega)).2
  rw [← history_eq_recon,zrow_rowOfNat] at h
  change (advance i 0 (B >>> o)).2.testBit 0 = y.testBit i at h
  have sh := shifted i 0 B o
  simp only [Nat.zero_shiftRight] at sh
  rw [← sh,Nat.testBit_shiftRight,Nat.add_zero] at h
  rw [at_col _ _ _ _ lt]
  exact h

/-- A one at a marked offset records a mismatch at some observed bit. -/
def mismatches (mask : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | b::bs, h => (if h%2=1 then mask ^^^ b else b) ||| mismatches mask bs (h >>> 1)

theorem matching {mask o : Nat} (flag : mask.testBit o=true)
    (bs : List Nat) (h : Nat) (ok : ∀ i (lt : i<bs.length), bs[i].testBit o=h.testBit i) :
    (mismatches mask bs h).testBit o=false := by
  induction bs generalizing h with
  | nil => simp [mismatches]
  | cons b bs ih =>
    have a := ok 0 (by simp)
    simp only [List.getElem_cons_zero,Nat.testBit_zero] at a
    have r := ih (h >>> 1) (by
      intro i hi
      rw [Nat.testBit_shiftRight,Nat.add_comm]
      exact ok (i+1) (by simp [hi]))
    rw [mismatches,Nat.testBit_or,r,Bool.or_false]
    split <;> rename_i e <;> simp [Nat.testBit_xor,a,e,flag]

def passes (H : Nat) (offsets heads : List Nat) (ws : List (List Bool)) :=
  let r := bundle H ws
  let table := cols H 0 r.1
  offsets.all fun q => heads.all fun h =>
    (r.2 &&& mismatches r.2 (table.drop q) h) == r.2

theorem exclude {H q y : Nat} {os hs : List Nat} {ws : List (List Bool)}
    (test : passes H os hs ws=true) (offset : q∈os) (head : y >>> q ∈ hs) :
    trace y H ∉ ws := by
  intro mem
  obtain ⟨o,flag,bits⟩ := locate mem
  have bad := eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp test _ offset) _ head)
  have miss := matching flag ((cols H 0 (bundle H ws).1).drop q) (y >>> q) (by
    intro i hi
    rw [List.getElem_drop,Nat.testBit_shiftRight]
    apply reconstruction bits
    rw [List.length_drop,length_cols] at hi
    omega)
  have eq := congrArg (fun z : Nat => z.testBit o) bad
  rw [Nat.testBit_and,flag,miss] at eq
  exact Bool.false_ne_true eq
#print axioms exclude
end ParallelTrace
