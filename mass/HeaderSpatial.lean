import SparseHeader
import TenthGap
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint Repeat84 MixedClock
namespace CountLift.Header.Spatial
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 8192

theorem band {r c Y : Nat} (mem : c∈MarkerBand.band) (top : Y >>> (r+50)=iterR 50 c)
    (t : Nat) : iter F t Y >>> (r+50+t) ∈ MarkerBand.band := by
  have rot : MarkerBand.band.all (fun x => decide (R x∈MarkerBand.band))=true := by decide +kernel
  rw [iter_F_shiftRight,top,← iterR_add]
  suffices ∀ n, iterR n c ∈ MarkerBand.band from this _
  intro n
  induction n with
  | zero => exact mem
  | succ n ih =>
    rw [iterR_succ']
    exact of_decide_eq_true (List.all_eq_true.mp rot _ ih)

theorem tileBit (n i : Nat) (hi : i<84*n) :
    (rep wave n 0).testBit i=wave.testBit (i%84) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [rep]
    by_cases h : i<84
    · rw [Nat.mod_eq_of_lt h]
      have e := congrArg (fun a : Nat => a.testBit i) (crop 84 wave (rep wave n 0))
      simpa only [Nat.testBit_mod_two_pow,decide_eq_true h,Bool.true_and] using e
    rw [show i=84+(i-84) by omega,← Nat.testBit_shiftRight,drop _ _ _ (by decide : wave<2^84),
      ih _ (by omega),Nat.add_mod, Nat.mod_self,Nat.zero_add,Nat.mod_mod]

theorem mismatch {q X : Nat} (head : X >>> q∈MarkerBand.band) :
    ∃ i, i<q+11 ∧ readBit X i≠clock i := by
  have test : MarkerBand.band.all (fun h => (List.range 84).all fun a =>
      (List.range 11).any fun j => h.testBit j != wave.testBit ((a+j)%84))=true := by decide +kernel
  obtain ⟨j,hj,diff⟩ := List.any_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp test _ head) (q%84) (List.mem_range.mpr (by omega)))
  rw [List.mem_range] at hj
  simp only [Nat.testBit_shiftRight,bne_iff_ne,Nat.mod_add_mod] at diff
  apply Classical.byContradiction
  intro no
  have eq : X%2^(q+11)=rep wave (q+1) 0%2^(q+11) := by
    apply (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mp
    apply List.ext_getElem
    · rw [trace_length,trace_length]
    intro i h _
    rw [trace_length] at h
    rw [trace_getElem _ _ _ h,trace_getElem _ _ _ h]
    have a : readBit X i=clock i := Classical.byContradiction (fun e => no ⟨i,h,e⟩)
    exact a.trans (wave_read q 0 i (by omega)).symm
  have e := congrArg (fun u : Nat => u.testBit (q+j)) eq
  simp only [Nat.testBit_mod_two_pow,decide_eq_true (by omega : q+j<q+11),Bool.true_and] at e
  exact diff (e.trans (tileBit _ _ (by omega)))
#print axioms mismatch

/-- A short accepted prefix already forbids premature resets. -/
theorem firstSix {y a : Nat} (s : SurvivesTo y (a+6)) (z : readBit y a=false) :
    trace (iter F a y) 6=block6 := by
  have even : a%2=0 := by
    apply Classical.byContradiction
    intro h
    have bad := odd_read (h:=a) (by omega) (survivesTo_mono (by omega) s)
    rw [z] at bad; contradiction
  have f := survivesTo_shift_at_even_zero y (a/2) 6 (survivesTo_mono (by omega) s)
  rw [show 2*(a/2)=a by omega] at f
  have mem := (mem_acceptedWords_iff _ _).mpr ⟨trace_length _ _,(f z).1⟩
  have chk : acceptedWords 6=[block6] := by decide +kernel
  rwa [chk,List.mem_singleton] at mem

-- Adapted from FixedFifth.locate with only four observations of slack.
theorem locate4 {y c : Nat} (live : SurvivesTo y (c+4)) (zero : readBit y 0=false)
    (miss : ∃ i, i<c ∧ readBit y i≠clock i) : FirstTen.NextTen y c := by
  obtain ⟨i,lt,bad⟩ := miss
  let P (t : Nat) := readBit y t ≠ clock t
  have least (n : Nat) (hn : P n) : ∃ t, t≤n ∧ P t ∧ ∀ u, u<t → ¬P u := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases e : ∃ u, u<n ∧ P u
      · obtain ⟨u,ltu,p⟩ := e
        obtain ⟨t,l,b,hb⟩ := ih u ltu p
        exact ⟨t,by omega,b,hb⟩
      exact ⟨n,Nat.le_refl _,hn,fun u l p => e ⟨u,l,p⟩⟩
  obtain ⟨t,bound,b,prior⟩ := least i bad
  unfold P at b
  have before (u : Nat) (l : u<t) : readBit y u=clock u :=
    Classical.byContradiction (prior u l)
  have pos : 0<t := by
    apply Classical.byContradiction
    intro h
    have et : t=0 := by omega
    rw [et,zero] at b
    exact b rfl
  let a := (t-1)/6*6
  have z := before a (by unfold a; omega)
  rw [show clock a=false by simp [clock,a]] at z
  have delta : t=a+6 := by
    by_cases h : t=a+6
    · exact h
    have l : 0<t-a ∧ t-a<6 ∧ a+(t-a)=t ∧ t%6≠0 := by unfold a;omega
    have f := firstSix (survivesTo_mono (by omega) live) z
    have e := congrArg (fun w : List Bool => w[t-a]?) f
    rw [List.getElem?_eq_getElem (by rw [trace_length];omega),
      trace_getElem _ _ _ l.2.1,← iter_F_add,l.2.2.1] at e
    have ok : block6[t-a]?=some true := by
      rcases (show t-a=1 ∨ t-a=2 ∨ t-a=3 ∨ t-a=4 ∨ t-a=5 by omega) with k|k|k|k|k <;> rw [k] <;> rfl
    exact False.elim (b ((Option.some.inj (e.trans ok)).trans (by simp [clock,l.2.2.2])))
  have bit : readBit y (a+6)=true := by
    rw [delta,show clock (a+6)=false by simp [clock,a]] at b
    cases h : readBit y (a+6) with
    | false => exact False.elim (b h)
    | true => rfl
  exact ⟨a,by omega,z,by simp [gap,bit],fun u hu => before _ (by omega)⟩

/-- One actual next ten, with no intervening ten. -/
def Step (Y t u : Nat) : Prop :=
  t≤u ∧ Complete Y u ∧ trace (iter F u Y) 10=block10 ∧ ∀ i, i<u-t+6 → readBit Y (t+i)=clock i

theorem step {r c Y t : Nat} (mem : c∈MarkerBand.band) (top : Y >>> (r+50)=iterR 50 c)
    (z : readBit Y t=false) (s : SurvivesTo Y (r+65+2*t)) :
    ∃ u, Step Y t u ∧ u+10≤r+64+2*t := by
  have even : t%2=0 := by
    apply Classical.byContradiction
    intro h
    have bad := odd_read (h:=t) (by omega) (survivesTo_mono (by omega) s)
    rw [z] at bad; contradiction
  have ok := survivesTo_shift_at_even_zero Y (t/2) (r+50+t+11+4) (survivesTo_mono (by omega) s)
  rw [show 2*(t/2)=t by omega] at ok
  obtain ⟨i,l,h,g,p⟩ := locate4 (ok z).1 z (mismatch (band mem top t))
  rw [reading] at h
  unfold gap at g
  rw [reading,← Nat.add_assoc] at g
  have e : gap Y (t+i)=10 := g
  have close := reset (survivesTo_mono (by omega) s) h
  rw [e] at close
  have ten : trace (iter F (t+i) Y) 10=block10 := by
    change _ = false::List.replicate 9 true
    apply List.ext_getElem
    · rw [trace_length];rfl
    intro j hj _
    rw [trace_length] at hj
    rw [trace_getElem _ _ _ hj]
    change readBit (iter F (t+i) Y) j = _
    rw [reading,gap_spec (survivesTo_mono (by omega) s) h _ (by omega),e]
    cases j with
    | zero => simp
    | succ j => rw [List.getElem_cons_succ,List.getElem_replicate];simp [hj]
  exact ⟨t+i,⟨by omega,⟨h,e,close⟩,ten,fun j hj => (reading _ _ _).symm.trans (p j (by omega))⟩,by omega⟩
#print axioms step
end CountLift.Header.Spatial
