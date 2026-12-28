import HeadBand
open Ruliology.CellularAutomata
open Rule30ZeroBoundary Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge Rule30LateTwins HeadBand

namespace History

def Agree (x y q : Nat) := ∀ i, q ≤ i → x.testBit i = y.testBit i

/-- Pull back one row with prescribed boundary bit. A reset factor in
the common outer portion synchronizes the two inverse computations. -/
theorem pull {x y q k : Nat} (a : Agree y (F x) q) (fac : Fac (F x) q k) (b : Bool) :
    ∃ z, z.testBit 0 = b ∧ F z = y ∧ Agree z x (q+3*k+3) := by
  let L := back b (rowOfNat y)
  have same (n : Nat) (hn : q+3*k+4 ≤ n) : L n = rowOfNat x n := by
    rw [rowOfNat_eq_back x n]
    apply sync (X := F x) (fun _ => rfl) _ fac n hn
    rintro (_|i) hi
    · omega
    · exact a i (by omega)
  obtain ⟨W,hW⟩ := Rule30ZeroBoundary.IntegerForm.finSupp_rowOfNat x
  let B := W+q+3*k+4
  have zero (i : Nat) (hi : B < i) : L i = false := by
    unfold B at hi
    rw [same i (by omega),hW i (by omega)]
  let z := natOfRow L B
  have eq (i : Nat) : rowOfNat z i = L i := by
    cases i with
    | zero => rfl
    | succ i => exact rowOfNat_natOfRow zero _ (by omega)
  refine ⟨z,eq 1,?_,fun i hi => (eq (i+1)).trans (same _ (by omega))⟩
  apply rowOfNat_ext
  intro i
  rw [rowOfNat_F_of_row eq]
  exact zrow_back _ _ _ (by omega)

def ok : Nat → Nat → List (Nat × Nat) → Bool
  | _, _, [] => true
  | c, bound, (i,k)::rest =>
    decide (i+3*k+4 ≤ bound ∧ (k=0 ∨ k=1)) &&
    (List.range (3*k+3)).all (fun j => (R c).testBit (i+j) == pat k j) &&
    ok (R c) i rest

/-- The list supplies reset factors in forward time order. -/
theorem rewind (cert : List (Nat × Nat)) (x q bound : Nat)
    (good : ok (x >>> q) bound cert = true) (w : List Bool) (len : w.length = cert.length) :
    ∃ z, trace z w.length = w ∧ iter F w.length z = iter F w.length x ∧
      Agree z x (q+bound) := by
  induction cert generalizing x q bound w with
  | nil =>
    have e : w = [] := List.length_eq_zero_iff.mp len
    subst w
    exact ⟨x,rfl,rfl,fun _ _ => rfl⟩
  | cons p rest ih =>
    obtain ⟨i,k⟩ := p
    cases w with
    | nil => simp at len
    | cons b w =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      simp only [ok,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
        List.mem_range,beq_iff_eq] at good
      rw [← F_shiftRight] at good
      obtain ⟨⟨⟨lim,kind⟩,bits⟩,next⟩ := good
      obtain ⟨y,ty,fy,a⟩ := ih (F x) (q+1) i next w len
      have f : Fac (F x) (q+1+i) k := by
        refine ⟨kind,fun j hj => ?_⟩
        have e := bits j hj
        rw [Nat.testBit_shiftRight] at e
        rw [show q+1+i+j = q+1+(i+j) by omega]
        exact e
      obtain ⟨z,bz,ez,az⟩ := pull a f b
      refine ⟨z,?_,?_,fun j hj => az _ (by omega)⟩
      · rw [List.length_cons,trace,bz,ez,ty]
      · rw [List.length_cons,iter_succ',iter_succ' F _ x,ez,fy]
def schedules : List (List (Nat × Nat)) := [
  [(333, 0), (326, 0), (319, 0), (312, 0), (304, 1), (298, 0), (289, 0), (277, 1), (268, 0), (263, 0), (258, 0), (253, 0), (247, 0), (241, 0), (236, 0), (212, 0), (204, 0), (195, 1), (189, 0), (177, 0), (157, 0), (148, 0), (131, 0), (125, 0), (117, 0), (101, 0), (87, 0), (75, 0), (65, 1), (53, 0), (36, 0), (22, 0), (12, 0), (0, 1)],
  [(304, 1), (298, 0), (289, 0), (277, 1), (268, 0), (263, 0), (258, 0), (253, 0), (247, 0), (241, 0), (236, 0), (228, 0), (222, 0), (210, 0), (203, 0), (195, 0), (181, 0), (175, 0), (156, 1), (150, 0), (144, 0), (131, 0), (124, 0), (113, 0), (91, 0), (82, 0), (65, 0), (59, 0), (52, 0), (46, 0), (36, 0), (31, 0), (22, 0), (16, 0)],
  [(319, 0), (312, 0), (304, 1), (298, 0), (289, 0), (277, 1), (268, 0), (263, 0), (258, 0), (253, 0), (247, 0), (241, 0), (236, 0), (228, 0), (222, 0), (210, 0), (203, 0), (195, 0), (181, 0), (175, 0), (156, 1), (150, 0), (144, 0), (131, 0), (124, 0), (113, 0), (91, 0), (82, 0), (65, 0), (47, 0), (35, 0), (20, 0), (13, 0), (4, 0)],
  [(380, 0), (340, 0), (333, 0), (326, 0), (319, 0), (312, 0), (304, 1), (286, 0), (270, 0), (265, 0), (260, 0), (255, 0), (248, 0), (243, 0), (231, 0), (222, 0), (210, 0), (202, 0), (190, 0), (181, 0), (157, 0), (149, 0), (141, 0), (120, 0), (100, 0), (88, 0), (82, 0), (69, 1), (58, 0), (50, 0), (42, 0), (29, 0), (20, 0), (10, 0)],
  [(298, 0), (289, 0), (277, 1), (268, 0), (263, 0), (258, 0), (253, 0), (247, 0), (241, 0), (236, 0), (228, 0), (222, 0), (210, 0), (203, 0), (195, 0), (181, 0), (175, 0), (156, 1), (150, 0), (144, 0), (131, 0), (124, 0), (113, 0), (91, 0), (82, 0), (65, 0), (59, 0), (52, 0), (46, 0), (36, 0), (31, 0), (22, 0), (16, 0), (6, 0)],
  [(326, 0), (319, 0), (312, 0), (304, 1), (298, 0), (289, 0), (277, 1), (268, 0), (263, 0), (258, 0), (253, 0), (247, 0), (241, 0), (236, 0), (212, 0), (204, 0), (195, 1), (189, 0), (177, 0), (157, 0), (148, 0), (131, 0), (125, 0), (117, 0), (101, 0), (87, 0), (75, 0), (65, 1), (53, 0), (36, 0), (24, 0), (19, 0), (9, 0), (2, 0)],
  [(312, 0), (304, 1), (298, 0), (289, 0), (277, 1), (268, 0), (263, 0), (258, 0), (253, 0), (247, 0), (241, 0), (236, 0), (228, 0), (222, 0), (210, 0), (203, 0), (195, 0), (181, 0), (175, 0), (156, 1), (150, 0), (144, 0), (131, 0), (124, 0), (113, 0), (91, 0), (82, 0), (65, 0), (59, 0), (52, 0), (46, 0), (36, 0), (25, 0), (12, 0)],
  [(340, 0), (333, 0), (326, 0), (319, 0), (312, 0), (304, 1), (286, 0), (270, 0), (265, 0), (260, 0), (255, 0), (248, 0), (243, 0), (231, 0), (222, 0), (210, 0), (202, 0), (190, 0), (181, 0), (157, 0), (149, 0), (141, 0), (120, 0), (100, 0), (88, 0), (82, 0), (69, 1), (58, 0), (50, 0), (42, 0), (29, 0), (20, 0), (10, 0), (2, 0)]]

set_option maxRecDepth 10000 in
theorem schedules_ok : s400.all (fun u => schedules.any (fun p =>
    decide (p.length = 34) && ok u 400 p)) = true := by decide +kernel

theorem histories {y t : Nat} (nz : y ≠ 0) (late : 1474 ≤ t)
    (w : List Bool) (len : w.length = 34) :
    ∃ z, trace z 34 = w ∧ iter F 34 z = iter F t y := by
  let q := y.log2+(t-34)+1-400
  have mem := g400.2 y nz (t-34) q (by omega) (by unfold q; omega)
  have h := List.all_eq_true.mp schedules_ok _ mem
  obtain ⟨p,_,law⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at law
  obtain ⟨z,a,b,_⟩ := rewind p _ _ _ law.2 w (len.trans law.1.symm)
  rw [len] at a b
  rw [← iter_F_add,Nat.sub_add_cancel (by omega : 34 ≤ t)] at b
  exact ⟨z,a,b⟩
#print axioms histories
end History
