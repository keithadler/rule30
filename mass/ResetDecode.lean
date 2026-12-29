import DeepReset
open Ruliology.CellularAutomata Rule30ZeroBoundary Rule30ZeroBoundary.IntegerForm
open Rule30ZeroCoastBridge Rule30SpacingRenormalization MassFrontier Adjacent
namespace DiagonalLedger
set_option maxHeartbeats 1400000

theorem notFour {G : Nat → Bool} (h : InB35 G) (r : Nat) :
    (G r && G (r+4))=false := by
  cases e : G r with
  | false => rfl
  | true =>
    obtain ⟨d,hd,nxt,inner⟩ := h.2 r e
    rcases hd with rfl|rfl
    · have a := (inB35_implies_spaced G h (r+3)).1
      rw [nxt] at a
      exact a
    rw [inner 4 (by decide) (by decide)];rfl

/-- On a 3/5 gate clock, the eight-column transform has a local inverse. -/
theorem inverseGate {G : Nat → Bool} (h : InB35 G) (r : Nat) :
    (transform G r && transform G (r+2))=G (r+4) := by
  have a := (inB35_implies_spaced G h (r+2)).2
  have c := (inB35_implies_spaced G h (r+4)).2
  have d := notFour h (r+2)
  unfold transform
  cases e : G (r+2) <;> cases f : G (r+4) <;> cases g : G (r+6) <;>
    simp [e,f,g,Nat.add_assoc] at a c d ⊢

theorem gatePair {G : Nat → Bool} (h : InB35 G) (r : Nat)
    (mid : transform G (r+2)=true) :
    xor (transform G r) (transform G (r+4))=true := by
  have a := inverseGate h r
  have c := inverseGate h (r+2)
  rw [mid,Bool.and_true] at a
  rw [mid,Bool.true_and] at c
  rw [a,c]
  exact mid

theorem dropEight {Y : Nat} {G : Nat → Bool} (h : InB35 G)
    (tr : ∀ t, readBit Y t=boundary G t) (t : Nat) :
    readBit (Y >>> 8) t=boundary (transform G) t := by
  have eq : ∀ i, 1≤i → rowOfNat (Y >>> 8) i=lam (boundary (transform G)) i := by
    rintro (_|i) l
    · omega
    change (Y >>> 8).testBit i=recon (boundary (transform G)) (i+1) 0
    rw [Nat.testBit_shiftRight,Nat.add_comm 8 i,←reconstruction_translate G (inB35_implies_spaced G h)]
    have e := history_eq_recon (rowOfNat Y) (i+9) 0
    rw [zrow_rowOfNat] at e
    refine e.trans (recon_local _ _ ?_)
    intro j _
    rw [zrow_rowOfNat_col1]
    exact tr _
  have e := zrow_congr eq t 1
  rw [zrow_rowOfNat_col1,zrow_lam] at e
  exact e

theorem decode {Y : Nat} {G : Nat → Bool} (h : InB35 G)
    (tr : ∀ t, readBit Y t=boundary G t) (t : Nat) :
    readBit Y (t+8)=(readBit (Y >>> 8) t || readBit (Y >>> 8) (t+4)) := by
  rw [tr,dropEight h tr,dropEight h tr]
  rcases Nat.mod_two_eq_zero_or_one t with even|odd
  · rw [show t+8=2*(t/2+4) by omega,show t+4=2*(t/2+2) by omega,
      show t=2*(t/2) by omega,boundary_even,boundary_even,boundary_even,
      show 2*(t/2)/2=t/2 by omega,←inverseGate h (t/2)]
    simp
  rw [show t+8=2*(t/2+4)+1 by omega,show t+4=2*(t/2+2)+1 by omega,
    show t=2*(t/2)+1 by omega,boundary_odd,boundary_odd,boundary_odd]
  rfl
#print axioms decode
end DiagonalLedger
