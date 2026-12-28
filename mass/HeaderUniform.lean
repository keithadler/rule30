import HeaderPath
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint Repeat84 MixedClock
namespace CountLift.Header.Spatial
set_option maxHeartbeats 3000000

theorem monotone {r a b n : Nat} (le : a≤b) : endAt r a n≤endAt r b n := by
  induction n with
  | zero => exact le
  | succ n ih => rw [endAt,endAt];omega

/-- Uniform in the position of the second ten. n counts additional tens. -/
def deadline (r n : Nat) := endAt r (r+53) n+1

theorem exact_deadline (r n : Nat) :
    deadline r n + (r+63) = 2^n*(2*r+117) := by
  unfold deadline
  rw [show 2*r+117=r+53+(r+64) by omega,← formula]
  omega

theorem more {r c Y W n : Nat} (mem : c∈MarkerBand.band)
    (top : Y >>> (r+50)=iterR 50 c) (cut : W≤r+34)
    (second : FirstTen.NextTen (iter F 16 Y) W)
    (s : SurvivesTo Y (deadline r n)) :
    ∃ j v, j+6<W ∧ Step Y 16 (16+j) ∧ Chain Y (26+j) n v ∧ v<deadline r n ∧
      n≤(Events Y (26+j) (deadline r n)).length := by
  obtain ⟨j,l,z,g,p⟩ := second
  rw [reading] at z
  unfold gap at g
  rw [reading,← Nat.add_assoc] at g
  have e : gap Y (16+j)=10 := g
  have le : 26+j≤endAt r (r+53) n := by
    have a := Nat.mul_le_mul_right (r+53+(r+64)) (Nat.one_le_pow n 2 (by decide))
    rw [← formula,Nat.one_mul] at a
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
  rw [show endAt r (r+53) n+1-10=(v+1-10)+(endAt r (r+53) n+1-10-(v+1-10)) by omega,
    List.range_add,List.filter_append,List.length_append]
  omega

theorem third_bound (r : Nat) : deadline r 1=3*r+171 := by
  unfold deadline
  rw [endAt,endAt]
  omega

/-- Termination reduces to bounding the number of successive tens at
selected widths. The bound may depend on the width. -/
theorem finite_chain_iff : MassDiverges ↔ ∀ b∈tips, ∀ c, Fits b c → ∀ p, p<16 → ∀ M,
    ∃ m n, M≤m ∧ ∀ Y : Nat, Y >>> (Deep.index p m+50)=iterR 50 c →
      Y%2^102=Deep.code → ∀ v, v≤endAt (Deep.index p m) 96 n → ¬Chain Y 96 n v := by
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
  refine ⟨m,endAt (Deep.index p m) 96 n+1,l,?_⟩
  intro Y top low _ s
  obtain ⟨v,path,le,_⟩ := uniform fit.1 top (Deep.observations low).2.1 s
  exact cut Y top low v le path

#print axioms exact_deadline
#print axioms more
#print axioms third_bound
#print axioms finite_chain_iff
end CountLift.Header.Spatial
