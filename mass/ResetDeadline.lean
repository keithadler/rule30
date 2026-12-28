import FixedFifth
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint Repeat84
open FixedFifth MixedClock
namespace SixMerge
set_option maxHeartbeats 4000000

/-- Advance by at most seven six-step gaps to restore a 16-tick head phase. -/
private theorem align (t : Nat) (even : t%2=0) :
    ∃ d : Nat, d≤42 ∧ d%6=0 ∧ (t+d)%16=0 := by
  let d := 6*((5*(t/2))%8)
  have eq : ∀ r : Fin 8, (2*r.val+6*((5*r.val)%8))%16=0 := by decide
  have e := eq ⟨t/2%8,by omega⟩
  refine ⟨d,by unfold d;omega,by unfold d;omega,?_⟩
  change (2*(t/2%8)+6*((5*(t/2%8))%8))%16=0 at e
  unfold d
  omega

theorem aligned_deadline {q b U t : Nat} (tip : b∈tips) (s : Six q b U)
    (phase : t%16=0) (same : ∀ i, i<q+343+t → readBit U (t+i)=clock i) :
    ¬SurvivesTo U (q+363+2*t) := by
  intro live
  have band : iter F t U >>> (q+343+t) ∈ tips := by
    rw [iter_F_shiftRight,show q+343=q+208+135 by omega,(returns_head s tip).1,
        show t=16*(t/16) by omega,Endpoint.cycle tip]
    exact tip
  have zero := same 0 (by omega)
  rw [Nat.add_zero] at zero
  have ok := survivesTo_shift_at_even_zero U (t/2) (q+343+t+20)
    (survivesTo_mono (by omega) live)
  rw [show 2*(t/2)=t by omega] at ok
  exact WaveReturn.deadline (by omega) band
    (fun i h => (reading U t i).trans (same i h)) (ok zero).1

/-- Earlier reset gaps are arbitrary. The time t is measured from the common
row at 208. A long six-clock prefix after t forces finite failure. -/
theorem reset_deadline {q b U t : Nat} (tip : b∈tips) (s : Six q b U)
    (same : ∀ i, i<q+427+t → readBit U (t+i)=clock i) :
    ¬SurvivesTo U (q+447+2*t) := by
  intro live
  have z := same 0 (by omega)
  rw [Nat.add_zero] at z
  have even : t%2=0 := by
    by_cases e : t%2=0
    · exact e
    have bad := odd_read (h:=t) (by omega) (survivesTo_mono (by omega) live)
    rw [z] at bad
    contradiction
  obtain ⟨d,bound,six,phase⟩ := align t even
  apply aligned_deadline tip s phase _ (survivesTo_mono (by omega) live)
  intro i h
  rw [Nat.add_assoc,same _ (by omega)]
  simp [clock,Nat.add_mod,six]

/-- Finite dichotomy. A survivor to the deadline must already have a ten
in the stated window, even for a reset chosen after inspecting the history. -/
theorem next_after_reset {q b U t : Nat} (tip : b∈tips) (s : Six q b U)
    (zero : readBit U t=false) (live : SurvivesTo U (q+447+2*t)) :
    FirstTen.NextTen (iter F t U) (q+427+t) := by
  have even : t%2=0 := by
    by_cases e : t%2=0
    · exact e
    have bad := odd_read (h:=t) (by omega) (survivesTo_mono (by omega) live)
    rw [zero] at bad
    contradiction
  have ok := survivesTo_shift_at_even_zero U (t/2) (q+427+t+10)
    (survivesTo_mono (by omega) live)
  rw [show 2*(t/2)=t by omega] at ok
  refine locate (ok zero).1 (by rw [reading,Nat.add_zero]; exact zero) ?_
  apply Classical.byContradiction
  intro no
  apply reset_deadline (t:=t) tip s _ live
  intro i h
  rw [← reading]
  exact Classical.byContradiction (fun e => no ⟨i,h,e⟩)
/-- A full ten gap must fit inside each such window, including its closing reset. -/
theorem ten_window {q b U a : Nat} (tip : b∈tips) (s : Six q b U)
    (live : SurvivesTo U (q+465+2*a)) :
    ∃ j, a≤j ∧ j+10<q+465+2*a ∧ readBit U j=false ∧ gap U j=10 ∧ readBit U (j+10)=false := by
  obtain ⟨d,hd,z,_⟩ := survivesTo_exists_reset_in_five_even_steps U ((a+1)/2) 1
    (by decide) (survivesTo_mono (by omega) live)
  let t := 2*((a+1)/2+d)
  have size : a≤t ∧ t≤a+9 := by unfold t;omega
  obtain ⟨i,l,h,g,_⟩ := next_after_reset (t:=t) tip s z (survivesTo_mono (by omega) live)
  rw [reading] at h
  unfold gap at g
  rw [reading,← Nat.add_assoc] at g
  have exactGap : gap U (t+i)=10 := g
  have endZero := reset (survivesTo_mono (by omega) live) h
  rw [exactGap,Nat.add_assoc] at endZero
  exact ⟨t+i,by omega,by omega,h,exactGap,by rw [Nat.add_assoc];exact endZero⟩

def boundary (q n : Nat) := (2^n-1)*(q+465)

theorem boundary_succ (q n : Nat) : boundary q (n+1)=q+465+2*boundary q n := by
  have pos : 0<(2:Nat)^n := Nat.pow_pos (by decide)
  unfold boundary
  rw [show (2:Nat)^(n+1)-1=1+2*(2^n-1) by rw [Nat.pow_succ];omega,
    Nat.add_mul, Nat.one_mul,Nat.mul_assoc]

/-- Each of n disjoint intervals contains a complete ten, for finite survivors. -/
theorem many_tens {q b U n : Nat} (tip : b∈tips) (s : Six q b U)
    (live : SurvivesTo U (boundary q n)) :
    ∀ r, r<n → ∃ j, boundary q r≤j ∧ j+10<boundary q (r+1) ∧
      readBit U j=false ∧ gap U j=10 ∧ readBit U (j+10)=false := by
  intro r h
  have le : boundary q (r+1)≤boundary q n := by
    unfold boundary
    exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right
      (Nat.pow_le_pow_right (by decide : 0<2) h) 1)
  rw [boundary_succ] at le ⊢
  exact ten_window tip s (survivesTo_mono le live)
#print axioms aligned_deadline
#print axioms reset_deadline
#print axioms next_after_reset
#print axioms ten_window
#print axioms many_tens
end SixMerge
