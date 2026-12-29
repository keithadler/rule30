import AltGaps
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier MixedClock Rule30PeriodicThreeFive
namespace CountLift.Header.AltFilm
open Spatial Barrier Repeat84
set_option maxHeartbeats 2000000

theorem livePrefix {Y n : Nat} (z : readBit Y 0=false) (pos : 0<n)
    (ok : TenFilm.Good Y n) : SurvivesTo Y (10*n+6) := by
  induction n generalizing Y with
  | zero => omega
  | succ n ih =>
    have pass : passes Y := (Interior.exactTest _).mp (ok 0 (by omega))
    have d := pass.1
    by_cases a : n=0
    · exact survivesTo_mono (by omega) ((pass_iff z).mp pass)
    obtain ⟨pre,ez⟩ := bridge pass
    have h := ih ez (by omega) (fun i l => ok (i+1) (by omega))
    apply survivesTo_mono (show 10*(n+1)+6≤departure Y+4+(10*n+6) by omega)
    unfold SurvivesTo
    rw [trace_add]
    exact (OddDescent.glue _ pre (trace (jump Y) (10*n+6)) h
      (by intro e;have b := trace_length (jump Y) (10*n+6);rw [e] at b;simp at b)).1

theorem tableFailure {Y n : Nat} (nz : Y≠0) (z : readBit Y 0=false)
    (excess : 650^(equalPairs Y 0 n+1)*weight Y 0 <
      357^(equalPairs Y 0 n+1)*weight Y (atGap Y 0 (n+1))) :
    ∃ i, i≤n ∧ ¬Interior.valid (Spatial.orbit Y i) := by
  apply Classical.byContradiction
  intro no
  have ok : TenFilm.Good Y (n+1) := fun i l =>
    Classical.byContradiction (fun bad => no ⟨i,by omega,bad⟩)
  have span := (MixedClock.span Y 0 n).2
  exact Nat.not_lt_of_ge (necessary nz z
    (survivesTo_mono (by omega) (livePrefix z (by omega) ok))) excess

/-- Digit one corresponds to one six and one ten. -/
theorem unitClock {X : Nat} (pass : passes X) (eq : departure X=12) :
    Pattern X 16 := by
  have a := pass.2.2
  rw [eq] at a
  have b : trace X 22=trace (rep wave 7 0) 6 ++ (block10++block6) := by
    have e := (signature_iff X 6).mp a
    rw [show 22=6+16 by rfl,trace_add,e.2]
    apply congrArg (fun w : List Bool => w ++ (block10++block6))
    apply List.ext_getElem
    · simp [trace_length]
    intro i hi _
    rw [trace_length] at hi
    rw [trace_getElem _ _ _ hi,trace_getElem _ _ _ hi]
    exact (e.1 i hi).trans (wave_read 6 0 i (by omega)).symm
  intro j l
  have h := congrArg (fun w : List Bool => w[j]?) b
  rw [List.getElem?_eq_getElem (by rw [trace_length];omega),trace_getElem _ _ _ (by omega)] at h
  have check : ∀ i : Fin 16, (trace (rep wave 7 0) 6 ++ (block10++block6))[i.val]?=some (boundary i.val) :=
    by decide +kernel
  exact Option.some.inj (h.trans (check ⟨j,l⟩))

theorem units {X n : Nat} (h : ∀ i, i<n →
    departure (Spatial.orbit X i)=12 ∧ Interior.valid (Spatial.orbit X i)) :
    Pattern X (16*n) := by
  induction n generalizing X with
  | zero => intro j l;omega
  | succ n ih =>
    obtain ⟨a,b⟩ := h 0 (by omega)
    change departure X=12 at a
    have f := ih (X:=jump X) (fun i hi => h (i+1) (by omega))
    rw [jump,a] at f
    intro j l
    by_cases small : j<16
    · exact unitClock ((Interior.exactTest _).mp b) a j small
    have r := f (j-16) (by omega)
    rw [reading,show 12+4+(j-16)=j by omega] at r
    unfold boundary at *
    rwa [show (j-16)%16=j%16 by omega] at r

#print axioms tableFailure
#print axioms units
end CountLift.Header.AltFilm
