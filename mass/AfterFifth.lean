import GateSearch
import ThreeStates
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier Endpoint Repeat84 WaveReturn
namespace Continuation
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 8192

def run (m : Nat) := 84*(2^88*m+1)
def Follows (Z n : Nat) := ∀ i, i<n → readBit Z i=clock i

theorem all_phases {m r Z : Nat} (lo : run m+47≤r) (hi : r≤run m+70)
    (h : Z >>> r∈FifthBand.band) (past : Follows Z (run m)) :
    ¬SurvivesTo Z (run m+88) := by
  obtain ⟨x,eq⟩ : ∃ x, Z=rep wave (2^88*m+1) x := ⟨_,WaveReturn.identify (by omega) past⟩
  rw [eq] at h ⊢
  have top : x >>> (r-run m)∈FifthBand.band := by
    have e := WaveReturn.high (2^88*m+1) x (r-run m)
    rw [show 84*(2^88*m+1)+(r-run m)=r by change run m+_=r;omega] at e
    rwa [← e]
  rw [show run m+88=84*(2^88*m)+(84+88) by unfold run;omega,transfer]
  apply GateSearch.bounded (q:=84*1+(r-run m)) (by omega) (by omega)
  · rw [WaveReturn.high];exact top
  exact fun i l => wave_read 0 _ _ (by omega)

theorem end_window {m r b Z : Nat} (lo : run m+47≤r) (hi : r≤run m+70)
    (tip : b∈tips) (h : Z >>> r=marker b) (past : Follows Z (run m)) :
    ¬SurvivesTo Z (run m+88) :=
  all_phases lo hi (by rw [h];exact (heads tip).2.2.2.1) past

theorem cutoff {m r b V : Nat} (lo : run m+47≤r) (hi : r≤run m+70)
    (tip : b∈tips) (g : Gate r b V) (past : Follows (iter F 24 V) (run m)) :
    ¬SurvivesTo V (24+(run m+88)) := by
  intro live
  have z : (iter F 24 V).testBit 0=false := past 0 (by unfold run;omega)
  exact end_window lo hi tip g past (survivesTo_shift_at_even_zero V 12 _ live z).1

theorem seventh_window {m r b V : Nat} (lo : run m+47≤r) (hi : r≤run m+70)
    (tip : b∈tips) (g : Gate r b V) (live : SurvivesTo V (24+(run m+88))) :
    FirstTen.NextTen V (24+run m) := by
  apply FixedFifth.locate (survivesTo_mono (by omega) live)
    (ResetCount.startZero (by omega : 0<24+(run m+88)) live)
  apply Classical.byContradiction
  intro no
  apply cutoff lo hi tip g _ live
  intro i lt
  rw [MixedClock.reading]
  have eq : readBit V (24+i)=clock (24+i) := Classical.byContradiction (fun e => no ⟨_,by omega,e⟩)
  rw [eq]
  simp [clock,Nat.add_mod]

def edge := 218913553831169481271 + 2^70 * marker (ChainBand.band[6]!)

theorem sharp (m : Nat) :
    ∃ Z, Z >>> (run m+70)=marker (ChainBand.band[6]!) ∧ Follows Z (run m) ∧
      SurvivesTo Z (run m+87) ∧ ¬SurvivesTo Z (run m+88) := by
  let Z := rep wave (2^88*m+1) edge
  have top : Z >>> (run m+70)=marker (ChainBand.band[6]!) := by
    unfold Z run
    rw [WaveReturn.high]
    decide +kernel
  have same : Follows Z (run m) := wave_read _ _
  refine ⟨Z,top,same,?_,end_window (m:=m) (by omega) (by omega)
    (List.mem_cons.mpr (.inl rfl)) top same⟩
  unfold Z run
  rw [show 2^88*m=2^87*(2*m) by rw [← Nat.mul_assoc],
    show 84*(2^87*(2*m)+1)+87=84*(2^87*(2*m))+(84+87) by omega,transfer]
  decide +kernel

theorem attain (m : Nat) (big : 264≤run m+70) :
    ∃ V, Gate (run m+70) (ChainBand.band[6]!) V ∧
      Follows (iter F 24 V) (run m) ∧ SurvivesTo V (24+(run m+87)) ∧
      ¬SurvivesTo V (24+(run m+88)) := by
  obtain ⟨Z,head,past,ok,_⟩ := sharp m
  have tip : ChainBand.band[6]!∈tips := List.mem_cons.mpr (.inl rfl)
  obtain ⟨V,g,t,e⟩ := prescribe big tip head (WaveReturn.sixes 4) (by decide)
  rw [← e] at past ok
  refine ⟨V,g,past,?_,cutoff (m:=m) (by omega) (by omega) tip g past⟩
  have glue (H : Nat) (s : SurvivesTo (iter F 24 V) (H+1)) : SurvivesTo V (24+(H+1)) := by
    unfold SurvivesTo
    rw [trace_add,t]
    exact (OddDescent.glue _ (blocks 4) _ s (by simp [trace])).1
  exact glue (run m+86) ok
#print axioms cutoff
#print axioms seventh_window
#print axioms attain
end Continuation
