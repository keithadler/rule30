import HeaderStop
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint Repeat84 MixedClock
namespace CountLift.Header.Spatial

/-- d ticks of the six-clock followed by a ten and six more observations. -/
def signature (d : Nat) :=
  seedOfTrace (trace (rep wave (d+1) 0) d ++ (block10 ++ block6))

theorem signature_iff (X d : Nat) :
    X%2^(d+16)=signature d ↔
    (∀ i, i<d → readBit X i=clock i) ∧ trace (iter F d X) 16=block10++block6 := by
  let Z := rep wave (d+1) 0
  obtain ⟨lt,tr⟩ := seedOfTrace_spec (trace Z d ++ (block10 ++ block6))
  rw [List.length_append,trace_length,show (block10++block6).length=16 by rfl] at lt tr
  unfold signature
  change X%2^(d+16)=seedOfTrace (trace Z d ++ (block10 ++ block6)) ↔ _
  rw [← Nat.mod_eq_of_lt lt,← (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1,tr,trace_add]
  constructor
  · intro h
    have a := congrArg (List.take d) h
    simp only [List.take_append_of_le_length (by rw [trace_length] <;> omega : d≤(trace X d).length),
      List.take_append_of_le_length (by rw [trace_length] <;> omega : d≤(trace Z d).length)] at a
    have eq : trace X d=trace Z d := by simpa [List.take_of_length_le,trace_length] using a
    rw [eq] at h
    refine ⟨?_,List.append_cancel_left h⟩
    intro i hi
    have g := congrArg (fun w : List Bool => w[i]?) eq
    simp only [List.getElem?_eq_getElem (by rw [trace_length];omega : i<(trace X d).length),
      List.getElem?_eq_getElem (by rw [trace_length];omega : i<(trace Z d).length),
      trace_getElem _ _ _ hi,Option.some.injEq] at g
    exact g.trans (wave_read d 0 i (by omega))
  rintro ⟨a,b⟩
  rw [b]
  congr 1
  apply List.ext_getElem
  · simp [trace_length]
  intro i hi _
  rw [trace_length] at hi
  rw [trace_getElem _ _ _ hi,trace_getElem _ _ _ hi]
  exact (a i hi).trans (wave_read d 0 i (by omega)).symm

theorem forced_signature {Y t u : Nat} (s : Step Y t u) (live : SurvivesTo Y (u+16)) :
    (iter F t Y)%2^(u-t+16)=signature (u-t) := by
  apply (signature_iff _ _).mpr
  refine ⟨fun i hi => (reading _ _ _).trans (s.2.2.2 i (by omega)),?_⟩
  rw [← iter_F_add,Nat.add_sub_of_le s.1,show 16=10+6 by rfl,trace_add,s.2.2.1,← iter_F_add,
    firstSix live s.2.1.2.2]


/-- No header hypothesis. Once scan finds a departure, survival for ten
observations from that bit determines the whole low prefix. -/
theorem local_test {Y n k : Nat} (zero : readBit Y 0=false)
    (found : scan Y n=k) (lt : k<n) (s : SurvivesTo Y (k+10)) :
    6≤k ∧ k%6=0 ∧ Y%2^(k+10)=signature (k-6) := by
  have miss : ∃ i, i<k+1 ∧ readBit Y i≠clock i := by
    apply Classical.byContradiction
    intro no
    have a := (agrees Y (k+1)).mpr (fun i hi => Classical.byContradiction (fun ne => no ⟨i,hi,ne⟩))
    have b := (scan_spec Y n).2.2
    rw [found] at b
    exact b lt (a k (by omega))
  obtain ⟨i,l,h,e,p⟩ := locate4 (survivesTo_mono (by omega) s) zero miss
  have close := reset (survivesTo_mono (by omega) s) h
  rw [e] at close
  have ten : trace (iter F i Y) 10=block10 := by
    change _ = false::List.replicate 9 true
    apply List.ext_getElem
    · rw [trace_length];rfl
    intro j hj _
    rw [trace_length] at hj
    rw [trace_getElem _ _ _ hj]
    change readBit (iter F i Y) j = _
    rw [reading,gap_spec (survivesTo_mono (by omega) s) h _ (by omega),e]
    cases j with
    | zero => simp
    | succ j => rw [List.getElem_cons_succ,List.getElem_replicate];simp [hj]

  have step0 : Step Y 0 i :=
    ⟨by omega,⟨h,e,close⟩,ten,fun j hj => by rw [Nat.zero_add];exact p j (by omega)⟩
  have a : scan Y n=i+6 := first step0 (by omega)
  have eq : k=i+6 := found.symm.trans a
  have div : i%6=0 := by
    have q := p i (by omega)
    rw [h] at q
    apply Classical.byContradiction
    intro ne
    simp [clock,ne] at q
  refine ⟨by omega,by omega,?_⟩
  rw [show k+10=i+16 by omega,show k-6=i by omega]
  exact forced_signature step0 (survivesTo_mono (by omega) s)

#print axioms forced_signature
#print axioms local_test
end CountLift.Header.Spatial

namespace CountLift.Header.Spatial
theorem local_iff {Y n k : Nat} (zero : readBit Y 0=false)
    (found : scan Y n=k) (lt : k<n) :
    SurvivesTo Y (k+10) ↔ 6≤k ∧ k%6=0 ∧ Y%2^(k+10)=signature (k-6) := by
  refine ⟨local_test zero found lt,?_⟩
  rintro ⟨lo,div,bits⟩
  rw [show k+10=k-6+16 by omega] at bits ⊢
  obtain ⟨a,b⟩ := (signature_iff _ _).mp bits
  unfold SurvivesTo
  rw [trace_add,b]
  exact (OddDescent.glue _ (sixBlocks (by omega) a) _ (by decide) (by decide)).1
#print axioms local_iff
end CountLift.Header.Spatial
