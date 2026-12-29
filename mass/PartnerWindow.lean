import PartnerTarget
import DeepFailure
open Ruliology.CellularAutomata Rule30ZeroBoundary Rule30ZeroBoundary.IntegerForm
open Rule30ZeroCoastBridge Rule30SpacingRenormalization MassFrontier Adjacent
namespace DiagonalLedger
set_option maxHeartbeats 1400000


theorem cone {L M : Nat → Bool} {N : Nat} (e : ∀ j, 1≤j → j≤N → L j=M j)
    (t j : Nat) (l : t+j≤N) : zrow L t j=zrow M t j := by
  induction t generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => exact e _ (by omega) (by omega)
  | succ t ih =>
    cases j with
    | zero => rfl
    | succ j => rw [zrow_succ,zrow_succ,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem dropWindow {Y H : Nat} {G : Nat → Bool} (h : InB35 G)
    (tr : ∀ t, t<H → readBit Y t=boundary G t) (t : Nat) (room : t+9≤H) :
    readBit (Y >>> 8) t=boundary (transform G) t := by
  have eq : ∀ i, 1≤i → i≤t+1 → rowOfNat (Y >>> 8) i=lam (boundary (transform G)) i := by
    rintro (_|i) l lim
    · omega
    change (Y >>> 8).testBit i=recon (boundary (transform G)) (i+1) 0
    rw [Nat.testBit_shiftRight,Nat.add_comm 8 i,←reconstruction_translate G (inB35_implies_spaced G h)]
    have e := history_eq_recon (rowOfNat Y) (i+9) 0
    rw [zrow_rowOfNat] at e
    refine e.trans (recon_local _ _ ?_)
    intro j sub
    rw [zrow_rowOfNat_col1]
    exact tr _ (by omega)
  have e := cone eq t 1 (Nat.le_refl _)
  rw [zrow_rowOfNat_col1,zrow_lam] at e
  exact e


theorem windowPair {X H : Nat} (live : SurvivesTo X H) (t : Nat) (room : t+17≤H) :
    readBit (X >>> 8) (t+4)=false →
    xor (readBit (X >>> 8) t) (readBit (X >>> 8) (t+8))=true := by
  obtain ⟨G,h,tr⟩ := (survivesTo_iff_prefB35 X H).mp live
  rw [dropWindow h tr _ (by omega),dropWindow h tr _ (by omega),dropWindow h tr _ (by omega)]
  rcases Nat.mod_two_eq_zero_or_one t with a|a
  · obtain ⟨r,rfl⟩ : ∃ r, t=2*r := ⟨t/2,by omega⟩
    rw [show 2*r+4=2*(r+2) by omega,show 2*r+8=2*(r+4) by omega,
      boundary_even,boundary_even,boundary_even]
    intro mid
    have e := gatePair h r (by simpa using mid)
    cases p : transform G r <;> cases q : transform G (r+4) <;> simp [p,q] at e ⊢
  rw [show t+4=2*(t/2+2)+1 by omega,boundary_odd]
  simp


theorem deadline {X : Nat} (low : X%65536=33110) (small : X%2^59<2^32) :
    ¬SurvivesTo X 59 := by
  have r : (X >>> 8)%2^51%256=129 := by rw [Nat.shiftRight_eq_div_pow];omega
  have h : (X >>> 8)%2^51<2^24 := by rw [Nat.shiftRight_eq_div_pow];omega
  obtain ⟨t,l,a,b⟩ := (miss_iff _ _).mp (cover h r)
  rw [readMod _ _ _ (by omega)] at a
  rw [readMod _ _ _ (by omega),readMod _ _ _ (by omega)] at b
  intro live
  have e := windowPair live t (by omega) a
  rw [b] at e
  simp at e

open CountLift.Header.Spatial in
theorem sixChecks {X : Nat} (low : X%65536=33110) (small : X%2^59<2^32) :
    ∃ j, j<6 ∧ ¬passes (orbit X j) := by
  apply Classical.byContradiction
  intro no
  have ok : ∀ i, i<6 → passes (orbit X i) :=
    fun i l => Classical.byContradiction (fun e => no ⟨i,l,e⟩)
  have z : readBit X 0=false := by
    change X.testBit 0=false
    rw [Nat.testBit_zero];simp;omega
  exact deadline low small (survivesTo_mono (by decide) (finitePass z ok))
#print axioms windowPair
#print axioms deadline
#print axioms sixChecks
end DiagonalLedger
