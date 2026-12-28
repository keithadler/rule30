import BandMask
import HeaderSpatial
import UnbalancedGaps
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier MixedClock GapBalance
namespace GapDrift
set_option maxHeartbeats 3000000


def Separated (y k : Nat) :=
  ∀ a b, a<b → ∃ i, i≤k+b ∧ readBit y (a+i) ≠ readBit y (b+i)

theorem ordinary {y : Nat} (nz : y≠0) : Separated y y.log2 :=
  fun _ _ lt => distinguish nz lt

theorem different {X Y u v : Nat} (a : X >>> u∈MarkerBand.band)
    (b : Y >>> v∈MarkerBand.band) (lt : u<v) :
    ∃ i, i<v+18 ∧ readBit X i≠readBit Y i := by
  obtain ⟨j,l,ne⟩ := HeaderOffset.separates a b (Nat.sub_pos_of_lt lt)
  rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight,show u+(v-u+j)=v+j by omega] at ne
  apply Classical.byContradiction
  intro bad
  have e : trace X (v+18)=trace Y (v+18) := by
    apply List.ext_getElem
    · rw [trace_length,trace_length]
    intro i h _
    rw [trace_length] at h
    rw [trace_getElem _ _ _ h,trace_getElem _ _ _ h]
    exact Classical.byContradiction (fun no => bad ⟨i,h,no⟩)
  have eq := (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mp e
  have z := congrArg (fun x : Nat => x.testBit (v+j)) eq
  simp only [Nat.testBit_mod_two_pow,decide_eq_true (by omega : v+j<v+18),Bool.true_and] at z
  exact ne z

theorem across {X Y r s c d : Nat} (m : c∈MarkerBand.band) (n : d∈MarkerBand.band)
    (h : X >>> (r+50)=iterR 50 c) (g : Y >>> (s+50)=iterR 50 d)
    (a b : Nat) (lt : r+a<s+b) :
    ∃ i, i≤s+67+b ∧ readBit X (a+i)≠readBit Y (b+i) := by
  obtain ⟨i,l,f⟩ := different (X:=iter F a X) (Y:=iter F b Y) (u:=r+50+a) (v:=s+50+b) (CountLift.Header.Spatial.band m h a)
    (CountLift.Header.Spatial.band n g b) (by omega)
  exact ⟨i,by omega,fun e => f ((reading X a i).trans (e.trans (reading Y b i).symm))⟩

theorem header {Y r c : Nat} (mem : c∈MarkerBand.band)
    (top : Y >>> (r+50)=iterR 50 c) : Separated Y (r+67) :=
  fun a b lt => across mem mem top top a b (by omega)

theorem aged {y t : Nat} (nz : y≠0) (late : 24938≤t) :
    Separated (iter F t y) (y.log2+t-5482) := by
  intro a b lt
  obtain ⟨i,h,e⟩ := different (u:=y.log2+t+a-5499) (v:=y.log2+t+b-5499)
    (MarkerBand.ready.2 y nz (t+a) (y.log2+t+a-5499) (by omega) (by omega))
    (MarkerBand.ready.2 y nz (t+b) (y.log2+t+b-5499) (by omega) (by omega)) (by omega)
  rw [iter_F_add t a y,iter_F_add t b y,reading (iter F t y) a i,reading (iter F t y) b i] at e
  exact ⟨i,by omega,e⟩

theorem splitBy {y a b k : Nat} (sep : Separated y k) (lt : a<b)
    (za : readBit y a=false) (zb : readBit y b=false)
    (live : SurvivesTo y (k+2*b+11)) :
    ∃ n, Same y a b n ∧ atGap y b n≤k+2*b ∧
      gap y (atGap y a n) ≠ gap y (atGap y b n) := by
  obtain ⟨i,hi,ne⟩ := sep a b lt
  suffices go : ∀ d n, Same y a b n → atGap y b n + d = b+i →
      ∃ m, Same y a b m ∧ atGap y b m≤k+2*b ∧
        gap y (atGap y a m) ≠ gap y (atGap y b m) from
    go i 0 (by intro j h; omega) rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro n e eq
    have o := offset e
    by_cases f : gap y (atGap y a n)=gap y (atGap y b n)
    · by_cases small : d≤gap y (atGap y b n)
      · have la := survivesTo_mono (show atGap y a n+11≤_ by omega) live
        have lb := survivesTo_mono (show atGap y b n+11≤_ by omega) live
        have u := gap_spec la (zeroAt za n la) d (by omega)
        have v := gap_spec lb (zeroAt zb n lb) d small
        rw [f,show atGap y a n+d=a+i by omega] at u
        rw [eq] at v
        exact False.elim (ne (u.trans v.symm))
      have := sizeGap y (atGap y b n)
      refine ih (d-gap y (atGap y b n)) (by omega) (n+1) ?_ ?_
      · intro j hj
        by_cases h : j=n
        · subst j; exact f
        exact e j (by omega)
      rw [atGap,advance]
      omega
    exact ⟨n,e,by omega,f⟩

#print axioms across
#print axioms aged
end GapDrift
