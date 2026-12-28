import GapSignature
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint Repeat84 MixedClock
namespace CountLift.Header.Spatial

def departure (Y : Nat) := scan Y (84*(Y.log2+1)+2)

theorem found (Y : Nat) : departure Y < 84*(Y.log2+1)+2 := by
  apply Nat.lt_of_not_ge
  intro h
  have a := (scan_spec Y _).2.1 (84*(Y.log2+1)+1) (by unfold departure at h;omega :
    84*(Y.log2+1)+1<scan Y (84*(Y.log2+1)+2))
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (by omega))),Nat.mul_add_mod] at a
  exact absurd a (by decide)

def passes (Y : Nat) :=
  let k := departure Y
  6≤k ∧ k%6=0 ∧ Y%2^(k+10)=signature (k-6)

def jump (Y : Nat) := iter F (departure Y+4) Y

theorem pass_iff {Y : Nat} (z : readBit Y 0=false) :
    passes Y ↔ SurvivesTo Y (departure Y+10) :=
  (local_iff z rfl (found Y)).symm

theorem bridge {Y : Nat} (ok : passes Y) :
    Blocks (trace Y (departure Y+4)) ∧ readBit (jump Y) 0=false := by
  obtain ⟨lo,div,bits⟩ := ok
  rw [show departure Y+10=departure Y-6+16 by omega] at bits
  obtain ⟨a,b⟩ := (signature_iff _ _).mp bits
  rw [show 16=10+6 by rfl,trace_add,← iter_F_add,show departure Y-6+10=departure Y+4 by omega] at b
  have ten : trace (iter F (departure Y-6) Y) 10=block10 := by
    have h := congrArg (List.take 10) b
    rw [List.take_append_of_le_length (by rw [trace_length];omega : 10≤(trace (iter F (departure Y-6) Y) 10).length),
      List.take_of_length_le (by rw [trace_length];omega)] at h
    exact h
  rw [ten] at b
  have six : trace (jump Y) 6=block6 := List.append_cancel_left b
  constructor
  · rw [show departure Y+4=departure Y-6+10 by omega,trace_add,ten]
    exact CountLift.Header.concat (sixBlocks (by omega) a) (.ten .empty)
  have bit := congrArg (fun w : List Bool => w[0]?) six
  rw [List.getElem?_eq_getElem (by rw [trace_length];decide),trace_getElem _ _ _ (by decide)] at bit
  exact Option.some.inj bit

def orbit (Y : Nat) : Nat → Nat
  | 0 => Y
  | n+1 => orbit (jump Y) n

theorem forever {Y : Nat} (z : readBit Y 0=false) :
    Immortal Y ↔ ∀ n, passes (orbit Y n) := by
  constructor
  · intro live n
    induction n generalizing Y with
    | zero => exact (pass_iff z).mpr (live _)
    | succ n ih =>
      have ok := (pass_iff z).mpr (live _)
      have ez := (bridge ok).2
      apply ih ez
      intro H
      have e : 2*((departure Y+4)/2)=departure Y+4 := by
        have := ok.2.1
        omega
      have h := survivesTo_shift_at_even_zero Y ((departure Y+4)/2) H (live _)
      rw [e] at h
      exact (h ez).1
  intro all H
  induction H generalizing Y with
  | zero => exact survivesTo_mono (by omega) ((pass_iff z).mp (all 0))
  | succ H ih =>
    obtain ⟨pre,ez⟩ := bridge (all 0)
    have nxt : ∀ n, passes (orbit (jump Y) n) := fun n => all (n+1)
    have live := ih ez nxt
    cases H with
    | zero => exact survivesTo_mono (by omega) ((pass_iff z).mp (all 0))
    | succ m =>
      apply survivesTo_mono (show m+1+1≤departure Y+4+(m+1) by omega)
      unfold SurvivesTo
      rw [trace_add]
      exact (OddDescent.glue _ pre (trace (jump Y) (m+1)) live
        (by intro e;have h := trace_length (jump Y) (m+1);rw [e] at h;simp at h)).1

theorem orbit_mass_iff : MassDiverges ↔ ∀ Y, readBit Y 0=false → ∃ n, ¬passes (orbit Y n) := by
  rw [← finite_seeds_terminate_iff_mass_diverges]
  constructor
  · intro dead Y z
    obtain ⟨H,bad⟩ := dead Y
    apply Classical.byContradiction
    intro no
    exact bad ((forever z).mpr (fun n => Classical.byContradiction (fun e => no ⟨n,e⟩)) H)
  intro stop Y
  apply Classical.byContradiction
  intro no
  have live : Immortal Y := fun H => Classical.byContradiction (fun e => no ⟨H,e⟩)
  obtain ⟨d,_,z,_⟩ := survivesTo_exists_reset_in_five_even_steps Y 0 1 (by decide) (live _)
  obtain ⟨n,bad⟩ := stop _ z
  exact bad ((forever z).mp (fun H => (survivesTo_shift_at_even_zero Y _ H (live _) z).1) n)

#print axioms forever
#print axioms orbit_mass_iff
end CountLift.Header.Spatial
