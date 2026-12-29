import ResetDecode
open Ruliology.CellularAutomata Rule30ZeroBoundary Rule30ZeroBoundary.IntegerForm
open Rule30ZeroCoastBridge Rule30SpacingRenormalization MassFrontier Adjacent
open CountLift.Header.Spatial
namespace DiagonalLedger
set_option maxHeartbeats 1800000

/-- Local prefix argument as in PrizeKit inB35_empty_iff_mass_diverges. -/
theorem clockOfLive {X : Nat} (live : Immortal X) :
    ∃ G, InB35 G ∧ ∀ t, readBit X t=boundary G t := by
  let G := fun r => !readBit X (2*r)
  have prefixEq (H : Nat) : ∃ J, InB35 J ∧ (∀ r, 2*r<H → G r=J r) ∧
      ∀ t, t<H → readBit X t=boundary J t := by
    obtain ⟨J,h,t⟩ := (survivesTo_iff_prefB35 X H).mp (live H)
    refine ⟨J,h,?_,t⟩
    intro r hr
    have a := t _ hr
    rw [boundary_even] at a
    unfold G readBit
    dsimp only at a
    rw [a,Bool.not_not]
  refine ⟨G,⟨?_,?_⟩,?_⟩
  · obtain ⟨J,h,e,_⟩ := prefixEq 1
    exact (e 0 (by decide)).trans h.1
  · intro r hr
    obtain ⟨J,h,e,_⟩ := prefixEq (2*r+11)
    rw [e r (by omega)] at hr
    obtain ⟨d,l,n,g⟩ := h.2 r hr
    exact ⟨d,l,(e _ (by omega)).trans n,fun i p q => (e _ (by omega)).trans (g _ p q)⟩
  intro t
  obtain ⟨J,h,e,f⟩ := prefixEq (t+1)
  rw [f t (by omega)]
  rcases Nat.mod_two_eq_zero_or_one t with a|a
  · conv => lhs; rw [show t=2*(t/2) by omega,boundary_even]
    conv => rhs; rw [show t=2*(t/2) by omega,boundary_even]
    rw [e _ (by omega)]
  rw [show t=2*(t/2)+1 by omega,boundary_odd,boundary_odd]

def Partner (Z : Nat) : Prop := ∀ t, readBit Z (t+4)=false →
    xor (readBit Z t) (readBit Z (t+8))=true

theorem paired {X : Nat} (live : Immortal X) : Partner (X >>> 8) := by
  obtain ⟨G,h,tr⟩ := clockOfLive live
  intro t
  rw [dropEight h tr,dropEight h tr,dropEight h tr]
  rcases Nat.mod_two_eq_zero_or_one t with a|a
  · obtain ⟨r,rfl⟩ : ∃ r, t=2*r := ⟨t/2,by omega⟩
    rw [show 2*r+4=2*(r+2) by omega,show 2*r+8=2*(r+4) by omega,
      boundary_even,boundary_even,boundary_even]
    intro mid
    have e := gatePair h r (by simpa using mid)
    cases p : transform G r <;> cases q : transform G (r+4) <;> simp [p,q] at e ⊢
  rw [show t+4=2*(t/2+2)+1 by omega,boundary_odd]
  simp

theorem viaPartner (test : ∀ Z : Nat, Z%256=129 → 2^12≤Z%2^39 → ¬Partner Z) :
    MassDiverges := by
  apply orbit_mass_iff.mpr
  intro Y z
  apply Classical.byContradiction
  intro no
  have g := (forever z).mpr (fun i => Classical.byContradiction (fun h => no ⟨i,h⟩))
  obtain ⟨X,low,hi,live⟩ := tenReset z g
  apply test (X >>> 8) _ _ (paired live)
  · rw [Nat.shiftRight_eq_div_pow];omega
  rw [Nat.shiftRight_eq_div_pow];omega
#print axioms paired
#print axioms viaPartner
end DiagonalLedger
