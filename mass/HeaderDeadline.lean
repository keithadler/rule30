import OuterWindow
import BoundedTens
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint Repeat84 Continuation
open FixedFifth MixedClock
namespace CountLift.Header
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 8192

theorem restore {r b c Y t : Nat} (tip : b∈tips) (fit : Fits b c)
    (top : Y >>> (r+50)=iterR 50 c) (phase : t%16=6) :
    iter F t Y >>> (r+3750+t) ∈ tips := by
  have test : MarkerBand.band.all (fun u => !(tips.any fun a => decide (u >>> 640=Continuation.marker a)) ||
      decide (iterR 6 (iterR 50 u >>> 3700)∈tips))=true := by decide +kernel
  have mem := List.all_eq_true.mp test _ fit.1
  have ok : (tips.any fun a => decide (c >>> 640=Continuation.marker a))=true :=
    List.any_eq_true.mpr ⟨b,tip,decide_eq_true fit.2⟩
  simp only [ok,Bool.not_true,Bool.false_or,decide_eq_true_eq] at mem
  rw [iter_F_shiftRight,show r+3750=r+50+3700 by omega,Nat.shiftRight_add,top,
    show t=6+16*(t/16) by omega,iterR_add,Endpoint.cycle mem]
  exact mem
/-- Advance by at most seven six-step gaps to restore a 16-tick head phase. -/
private theorem align (t : Nat) (even : t%2=0) :
    ∃ d : Nat, d≤42 ∧ d%6=0 ∧ (t+d)%16=6 := by
  let d := 6*((5*(t/2+5))%8)
  have eq : ∀ r : Fin 8, (2*r.val+6*((5*(r.val+5))%8))%16=6 := by decide
  have e := eq ⟨t/2%8,by omega⟩
  refine ⟨d,by unfold d;omega,by unfold d;omega,?_⟩
  change (2*(t/2%8)+6*((5*(t/2%8+5))%8))%16=6 at e
  unfold d
  omega

theorem aligned_deadline {q b c U t : Nat} (tip : b∈tips) (fit : Fits b c) (s : U >>> (q+50)=iterR 50 c)
    (phase : t%16=6) (same : ∀ i, i<q+3750+t → readBit U (t+i)=clock i) :
    ¬SurvivesTo U (q+3770+2*t) := by
  intro live
  have band : iter F t U >>> (q+3750+t) ∈ tips := restore tip fit s phase
  have zero := same 0 (by omega)
  rw [Nat.add_zero] at zero
  have ok := survivesTo_shift_at_even_zero U (t/2) (q+3750+t+20)
    (survivesTo_mono (by omega) live)
  rw [show 2*(t/2)=t by omega] at ok
  exact WaveReturn.deadline (by omega) band
    (fun i h => (reading U t i).trans (same i h)) (ok zero).1

/-- Earlier reset gaps are arbitrary. The time t is measured from the header
row. A long six-clock prefix after t forces finite failure. -/
theorem reset_deadline {q b c U t : Nat} (tip : b∈tips) (fit : Fits b c) (s : U >>> (q+50)=iterR 50 c)
    (same : ∀ i, i<q+3834+t → readBit U (t+i)=clock i) :
    ¬SurvivesTo U (q+3854+2*t) := by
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
  apply aligned_deadline tip fit s phase _ (survivesTo_mono (by omega) live)
  intro i h
  rw [Nat.add_assoc,same _ (by omega)]
  simp [clock,Nat.add_mod,six]

/-- Finite dichotomy. A survivor to the deadline must already have a ten
in the stated window, even for a reset chosen after inspecting the history. -/
theorem next_after_reset {q b c U t : Nat} (tip : b∈tips) (fit : Fits b c) (s : U >>> (q+50)=iterR 50 c)
    (zero : readBit U t=false) (live : SurvivesTo U (q+3854+2*t)) :
    FirstTen.NextTen (iter F t U) (q+3834+t) := by
  have even : t%2=0 := by
    by_cases e : t%2=0
    · exact e
    have bad := odd_read (h:=t) (by omega) (survivesTo_mono (by omega) live)
    rw [zero] at bad
    contradiction
  have ok := survivesTo_shift_at_even_zero U (t/2) (q+3834+t+10)
    (survivesTo_mono (by omega) live)
  rw [show 2*(t/2)=t by omega] at ok
  refine locate (ok zero).1 (by rw [reading,Nat.add_zero]; exact zero) ?_
  apply Classical.byContradiction
  intro no
  apply reset_deadline (t:=t) tip fit s _ live
  intro i h
  rw [← reading]
  exact Classical.byContradiction (fun e => no ⟨i,h,e⟩)
/-- A full ten gap must fit inside each such window, including its closing reset. -/
theorem ten_window {q b c U a : Nat} (tip : b∈tips) (fit : Fits b c) (s : U >>> (q+50)=iterR 50 c)
    (live : SurvivesTo U (q+3872+2*a)) :
    ∃ j, a≤j ∧ j+10<q+3872+2*a ∧ readBit U j=false ∧ gap U j=10 ∧ readBit U (j+10)=false := by
  obtain ⟨d,hd,z,_⟩ := survivesTo_exists_reset_in_five_even_steps U ((a+1)/2) 1
    (by decide) (survivesTo_mono (by omega) live)
  let t := 2*((a+1)/2+d)
  have size : a≤t ∧ t≤a+9 := by unfold t;omega
  obtain ⟨i,l,h,g,_⟩ := next_after_reset (t:=t) tip fit s z (survivesTo_mono (by omega) live)
  rw [reading] at h
  unfold gap at g
  rw [reading,← Nat.add_assoc] at g
  have exactGap : gap U (t+i)=10 := g
  have endZero := reset (survivesTo_mono (by omega) live) h
  rw [exactGap,Nat.add_assoc] at endZero
  exact ⟨t+i,by omega,by omega,h,exactGap,by rw [Nat.add_assoc];exact endZero⟩

end CountLift.Header
