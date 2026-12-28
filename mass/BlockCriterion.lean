import BlockEscape
import PairFloor
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80
namespace Endpoint
set_option exponentiation.threshold 4096

/-- Even after excluding the catalogue, every pair still occurs through
the free part. This compares the restricted and unrestricted quantifiers. -/
theorem short_survivors (M N : Nat) (forecast : Nat → Nat → Bool) :
    ∃ Q, M≤Q ∧ 293≤Q ∧ Q≤max M 293+16*N ∧
      ∀ q, Q≤q → q<Q+16 → ∀ b∈tips, ∀ w∈words 158, ∀ v∈words 158,
        ∃ Y, Locked q b Y ∧ trace Y 158=v ∧ SurvivesTo Y (q-135) ∧
          (∀ z, z<N → ¬Matches Y 158 (max M 293+16*(N+1)+40) (forecast z)) ∧
          ∃ h∈reps, ∃ x, Row (q+1641) h 158 Y (q-135) x ∧ trace x 158=w := by
  obtain ⟨Q,l,r,miss⟩ := clear_block (show 293≤max M 293 by omega) N 16 forecast
  refine ⟨Q,by omega,by omega,r,?_⟩
  intro q ql qr b tip w mw v mv
  have ok : ¬MissingPair q b (q-135) w v := by
    intro a
    have k := pair_floor (by omega) tip (by omega) mw mv a
    omega
  apply Classical.byContradiction
  intro no
  apply ok
  apply (first_free (by omega) tip (by omega) mw mv).mpr
  intro Y k tr s
  obtain ⟨h,hp,lifted⟩ := lift (by omega) tip k.1
  obtain ⟨x,a,e⟩ := realized (by omega) hp lifted (by omega) s w (sound mw).1 (sound mw).2
  exact no ⟨Y,k,tr,s,miss q ql qr b Y k,h,hp,x,a,e⟩

/-- A single collection of N arbitrary continuations across 16(N+1)
consecutive widths. Each width and tip gets its own choice of v. -/
def BlockCover (A N H : Nat) (forecast : Nat → Nat → Bool) :=
  ∀ q, A≤q → q<A+16*(N+1) → ∀ b∈tips, ∃ v∈words 158, ∀ Y, Locked q b Y →
    trace Y 158=v → SurvivesTo Y H →
    ∃ z, z<N ∧ Matches Y 158 (A+16*(N+1)+40) (forecast z)

theorem block_iff (size : Nat → Nat) : MassDiverges ↔ ∀ M,
    ∃ A H, M≤A ∧ 293≤A ∧ A+16*(size A+1)+198≤H ∧
      ∃ forecast, BlockCover A (size A) H forecast := by
  constructor
  · intro md M
    let A := M+293
    let B := A+16*(size A+1)+198
    obtain ⟨H,ok⟩ := FiniteTransfer.stabilize (2^(B+1800))
    obtain ⟨v,hv,lv,_⟩ := fill_even (n:=158) (by decide) (by decide)
    have mem := complete hv
    rw [lv] at mem
    refine ⟨A,H+B,by unfold A;omega,by unfold A;omega,by unfold B;omega,fun _ _ => false,?_⟩
    intro q lo hi b tip
    refine ⟨v,mem,?_⟩
    intro Y k _ s
    have bound : tips.all (fun a => decide (a<2^1800))=true := by decide +kernel
    have small : Y<2^(B+1800) := by
      have e := k.1
      rw [Nat.shiftRight_eq_div_pow] at e
      have bs := of_decide_eq_true (List.all_eq_true.mp bound _ tip)
      have lt : Y<2^1800*2^q := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mp (e ▸ bs)
      rw [← Nat.pow_add] at lt
      exact Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) (by unfold B;omega))
    obtain ⟨T,dead⟩ := finite_seeds_terminate_iff_mass_diverges.mpr md Y
    exact False.elim (dead (ok Y small (survivesTo_mono (by omega) s) T))
  intro tests
  apply pair_iff.mpr
  intro b tip p hp M
  obtain ⟨A,H,l,wide,time,f,cover⟩ := tests M
  obtain ⟨Q,lo,hi,miss⟩ := clear_block wide (size A) 16 f
  let q := Q+(p+16-Q%16)%16
  have r : Q≤q ∧ q<Q+16 ∧ q%16=p := by unfold q;omega
  obtain ⟨v,mv,all⟩ := cover q (by omega) (by omega) b tip
  refine ⟨q,H,by omega,by omega,r.2.2,by omega,v,mv,v,mv,?_⟩
  apply (first_free (by omega) tip (by omega) mv mv).mpr
  intro Y k tr s
  obtain ⟨z,hz,e⟩ := all Y k tr s
  exact miss q r.1 r.2.1 b Y k z hz e
#print axioms short_survivors
#print axioms block_iff
end Endpoint
