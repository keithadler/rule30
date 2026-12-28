import PhaseBatch
import PhaseResidual
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Adjacent MassFrontier HeadBand FiniteTransfer PhaseStep
namespace Frame80

/-- A single finite residual test implies a full cover, with no
choice of stabilization time in the forward implication. -/
def Screen (b T : Nat) := 225≤b ∧ 374≤T ∧ b+113≤T ∧
  ∀ k, 233≤k → k≤b+6 → k%2=b%2 → ∀ h∈reps, ∀ y,
    Residual k h y → ¬SurvivesTo y (T-k)

theorem screen_cover {b T : Nat} (test : Screen b T) : Cover b T := by
  obtain ⟨lo,large,time,stop⟩ := test
  intro d le even h mem
  refine ⟨0,code,T-(b+d),by decide +kernel,by omega,?_⟩
  rw [Nat.mul_zero,Nat.add_zero]
  exact chain (b := b+6) (p := b%2) (fun _ l u _ _ m => both l u m)
    large (by omega) stop (b+d) (by omega) (by omega) (by omega) h mem

def NoResidual (p : Nat) := ∀ k, 233≤k → k%2=p → ∀ h∈reps, ∀ y, Residual k h y → ¬Immortal y

theorem residual_iff {p : Nat} (hp : p<2) : NoResidual p ↔ Excludes p := by
  constructor
  · intro stop
    apply (recurring_iff hp).mp
    intro N
    let b := 2*N+226+p
    have par : b%2=p := by unfold b; omega
    obtain ⟨D,stab⟩ := stabilize (2^(b+7))
    refine ⟨b,b+D+374,by unfold b; omega,par,screen_cover
      ⟨by unfold b; omega,by omega,by omega,?_⟩⟩
    intro k lo hi pk h mem y res surv
    apply stop k lo (by omega) h mem y res
    exact stab _ (Nat.lt_of_lt_of_le res.1.1 (Nat.pow_le_pow_right (by decide) (by omega)))
      (survivesTo_mono (by omega) surv)
  · intro ex k _ pk _ _ y r
    exact ex y (by rw [r.1.2.2.1]; exact pk)

theorem residual_mass : NoResidual 0 ∧ NoResidual 1 ↔ MassDiverges := by
  rw [residual_iff (by decide : 0<2),residual_iff (by decide : 1<2),
    ← phase_iff,← phase_iff,mass_iff]

set_option maxRecDepth 10000
/-- The two actual base checks cannot be propagated by merely adding
eight observations. Both parities have a surviving extension. -/
theorem base_counter :
    ∀ p : Nat, p<2 → ∃ k h y, k%2=p ∧ h∈reps ∧ ClearAt k h code 142 ∧
      Row (k+8) h y ∧ SurvivesTo y 150 ∧ ¬SurvivesTo y 151 ∧ found k h y=false := by
  intro p hp
  suffices a : ∃ k h y, k%2=p ∧ h∈reps ∧ 225≤k ∧ k≤232 ∧
      Row (k+8) h y ∧ SurvivesTo y 150 ∧ ¬SurvivesTo y 151 by
    obtain ⟨k,h,y,par,rep,lo,hi,row,live,dead⟩ := a
    have ban := both lo hi rep
    refine ⟨k,h,y,par,rep,ban,row,live,dead,?_⟩
    cases eq : found k h y with
    | false => rfl
    | true =>
      obtain ⟨x,⟨_,nz,size,low,head⟩,ok,meet⟩ := (exact_search (by omega)).mp eq
      exact False.elim (ban x nz size head low (inherit (H := 36) ok meet
        (survivesTo_mono (by decide) live)))
  rcases (show p=0 ∨ p=1 by omega) with rfl|rfl
  · refine ⟨232,1101337690433202424432760815348,
      3070081401486130596452525859129455718792666145773497430824062776422400342,?_⟩
    unfold Row
    decide +kernel
  · refine ⟨231,992145261121046494135603373358,
      1382848666761880558509069831667698996229225983216062072696678596885840214,?_⟩
    unfold Row
    decide +kernel
#print axioms screen_cover
#print axioms residual_mass
#print axioms base_counter
end Frame80
