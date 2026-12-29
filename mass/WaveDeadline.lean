import WaveAge
import HeaderUniform
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint Repeat84 MixedClock
namespace CountLift.Header.Pullback
open Spatial Barrier
set_option maxHeartbeats 3000000

theorem stepAt {Y t H : Nat} (cap : t+departure (iter F t Y)+4≤H)
    (z : readBit Y t=false) (s : SurvivesTo Y (H+1)) :
    ∃ u, Step Y t u ∧ u+10≤H := by
  let X := iter F t Y
  let k := departure X
  change t+k+4≤H at cap
  have miss : ∃ i, i<k+1 ∧ readBit X i≠clock i := by
    apply Classical.byContradiction
    intro no
    have a := (agrees X (k+1)).mpr (fun i hi => Classical.byContradiction (fun ne => no ⟨i,hi,ne⟩))
    exact (scan_spec X _).2.2 (found X) (a k (by omega))
  have even : t%2=0 := by
    apply Classical.byContradiction
    intro h
    have bad := odd_read (h:=t) (by omega) (survivesTo_mono (by omega) s)
    rw [z] at bad; contradiction
  have ok := survivesTo_shift_at_even_zero Y (t/2) (k+1+4) (survivesTo_mono (by omega) s)
  rw [show 2*(t/2)=t by omega] at ok
  obtain ⟨i,l,h,g,p⟩ := locate4 (ok z).1 z miss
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

theorem step {r c Y t : Nat} (mem : c∈MarkerBand.band) (top : Y >>> (r+50)=iterR 50 c)
    (z : readBit Y t=false) (s : SurvivesTo Y (limit r t+1)) :
    ∃ u, Step Y t u ∧ u+10≤limit r t :=
  stepAt (bound mem top t) z s

theorem growth (r t n : Nat) : t≤budget r t n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [budget]; unfold limit; omega

theorem monotone {r a b n : Nat} (le : a≤b) : budget r a n≤budget r b n := by
  induction n with
  | zero => exact le
  | succ n ih => rw [budget,budget];unfold limit;omega

theorem uniform {r c Y t n : Nat} (mem : c∈MarkerBand.band)
    (top : Y >>> (r+50)=iterR 50 c) (z : readBit Y t=false)
    (s : SurvivesTo Y (budget r t n+1)) :
    ∃ v, Spatial.Chain Y t n v ∧ v≤budget r t n ∧ readBit Y v=false := by
  induction n with
  | zero => exact ⟨t,rfl,Nat.le_refl _,z⟩
  | succ n ih =>
    rw [budget] at s ⊢
    obtain ⟨a,prev,l,zero⟩ := ih (survivesTo_mono (by unfold limit;omega) s)
    have le : limit r a≤limit r (budget r t n) := by unfold limit;omega
    obtain ⟨u,h,b⟩ := step mem top zero (survivesTo_mono (by omega) s)
    exact ⟨u+10,⟨a,u,prev,h,rfl⟩,by omega,h.2.1.2.2⟩

def deadline (r n : Nat) := budget r (r+53) n+1

theorem geometric (r n : Nat) :
    15^n*(deadline r n+(r+63))≤28^n*(2*r+117) := by
  unfold deadline
  rw [show 2*r+117=r+64+(r+53) by omega,show budget r (r+53) n+1+(r+63)=r+64+budget r (r+53) n by omega]
  exact rate (Nat.le_refl _) _

theorem more {r c Y W n : Nat} (mem : c∈MarkerBand.band)
    (top : Y >>> (r+50)=iterR 50 c) (cut : W≤r+34)
    (second : FirstTen.NextTen (iter F 16 Y) W)
    (s : SurvivesTo Y (deadline r n)) :
    ∃ j v, j+6<W ∧ Step Y 16 (16+j) ∧ Spatial.Chain Y (26+j) n v ∧ v<deadline r n ∧
      n≤(Events Y (26+j) (deadline r n)).length := by
  obtain ⟨j,l,z,g,p⟩ := second
  rw [reading] at z
  unfold gap at g
  rw [reading,← Nat.add_assoc] at g
  have e : gap Y (16+j)=10 := g
  have le : 26+j≤budget r (r+53) n := by
    have a : r+53≤budget r (r+53) n := growth _ _ _
    omega
  unfold deadline at s ⊢
  have ok : SurvivesTo Y (16+j+11) := survivesTo_mono (by omega) s
  have close := reset ok z
  rw [e,show 16+j+10=26+j by omega] at close
  have ten : trace (iter F (16+j) Y) 10=block10 := by
    change _ = false::List.replicate 9 true
    apply List.ext_getElem
    · rw [trace_length];rfl
    intro i hi _
    rw [trace_length] at hi
    rw [trace_getElem _ _ _ hi]
    change readBit (iter F (16+j) Y) i = _
    rw [reading,gap_spec ok z _ (by omega),e]
    cases i with
    | zero => simp
    | succ i => rw [List.getElem_cons_succ,List.getElem_replicate];simp [hi]
  have bound := monotone (r:=r) (n:=n) (show 26+j≤r+53 by omega)
  obtain ⟨v,h,a,_⟩ := uniform (n:=n) mem top close (survivesTo_mono (by omega) s)
  refine ⟨j,v,l,⟨by omega,⟨z,e,by rwa [show 16+j+10=26+j by omega]⟩,ten,
    fun i hi => (reading _ _ _).symm.trans (p _ (by omega))⟩,h,by omega,?_⟩
  have b := (count h).2
  unfold Events at b ⊢
  rw [show budget r (r+53) n+1-10=(v+1-10)+(budget r (r+53) n+1-10-(v+1-10)) by omega,
    List.range_add,List.filter_append,List.length_append]
  omega

theorem third_bound (r : Nat) : deadline r 1=(41*r+2314)/15+1 := by
  unfold deadline
  rw [budget,budget]
  unfold limit
  omega

/-- Termination reduces to bounding the number of successive tens at
selected widths. The bound may depend on the width. -/
theorem finite_chain_iff : MassDiverges ↔ ∀ b∈tips, ∀ c, Fits b c → ∀ p, p<16 → ∀ M,
    ∃ m n, M≤m ∧ ∀ Y : Nat, Y >>> (Deep.index p m+50)=iterR 50 c →
      Y%2^102=Deep.code → ∀ v, v≤budget (Deep.index p m) 96 n → ¬Spatial.Chain Y 96 n v := by
  constructor
  · intro md b tip c fit p hp M
    obtain ⟨H,ok⟩ := FiniteTransfer.stabilize ((iterR 50 c+1)*2^(Deep.index p M+50))
    refine ⟨M,H+1,Nat.le_refl _,?_⟩
    intro Y top low v _ path
    have a := (count path).1
    obtain ⟨T,dead⟩ := finite_seeds_terminate_iff_mass_diverges.mpr md Y
    apply dead
    refine ok Y ?_ (survivesTo_mono (by omega) (accepted (ninePrefix low) path (by omega))) T
    rw [Nat.shiftRight_eq_div_pow] at top
    exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mp (by omega)
  intro test
  apply Deep.tenth_iff.mpr
  intro b tip c fit p hp M
  obtain ⟨m,n,l,cut⟩ := test b tip c fit p hp M
  refine ⟨m,budget (Deep.index p m) 96 n+1,l,?_⟩
  intro Y top low _ s
  obtain ⟨v,path,le,_⟩ := uniform fit.1 top (Deep.observations low).2.1 s
  exact cut Y top low v le path


#print axioms uniform
#print axioms geometric
#print axioms more
#print axioms third_bound
#print axioms finite_chain_iff
end CountLift.Header.Pullback
