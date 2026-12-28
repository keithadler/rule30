import WaveProbeTransfer
import BlockCriterion
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Repeat84
namespace Endpoint
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem same_phase {Y q b t : Nat} (lock : Locked q b Y) (aligned : t%16=0) :
    iter F t Y >>> (q-135+t) ∈ deepTips := by
  have chk : deepTips.all (fun a => decide (iterR 16 a=a))=true := by decide +kernel
  have cyc : ∀ n, iterR (16*n) (Y >>> (q-135))=Y >>> (q-135) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show 16*(n+1)=16*n+16 by omega,iterR_add,ih]
      exact of_decide_eq_true (List.all_eq_true.mp chk _ lock.2)
  rw [iter_F_shiftRight,show t=16*(t/16) by omega,cyc]
  exact lock.2

/-- Earlier observations are unrestricted. The pattern starts at tick t. -/
def PatternAt (Y t m : Nat) :=
  (∀ i, i<WaveReturn.shift m+84 → readBit (iter F t Y) i=clock i) ∧
  trace (iter F (WaveReturn.shift m) (iter F t Y)) 158=probe

theorem moving {Y q b t m : Nat} (wide : 293≤q) (lock : Locked q b Y)
    (aligned : t%16=0) (low : WaveReturn.shift m+294≤q+t)
    (high : q+t≤WaveReturn.shift m+333) (pat : PatternAt Y t m) :
    ¬SurvivesTo Y (t+(WaveReturn.shift m+209)) := by
  intro s
  apply WaveReturn.mixed_probe (q:=q-135+t) (by omega) (by omega)
    (same_phase lock aligned) pat.1 pat.2
  have zero : (iter F t Y).testBit 0=false := pat.1 0 (by omega)
  rw [show t=2*(t/2) by omega] at s zero ⊢
  exact (survivesTo_shift_at_even_zero Y (t/2) _ s zero).1

def stride : Nat := 84*2^125

/-- The transfer applies at every q, with s specifying a lower bound
on how much arbitrary history must be left before the pattern. -/
theorem placement (q s : Nat) :
    ∃ t m, t%16=0 ∧ s≤t ∧ t≤s+stride+309 ∧
      WaveReturn.shift m+294≤q+t ∧ q+t≤WaveReturn.shift m+309 := by
  let m := (q+s)/stride+1
  let A := WaveReturn.shift m
  have e : A=stride*((q+s)/stride)+stride := by
    unfold A WaveReturn.shift m stride
    rw [← Nat.mul_assoc,Nat.mul_succ]
  have r : q+s<A ∧ A≤q+s+stride := by
    have h := Nat.mod_add_div (q+s) stride
    have lt := Nat.mod_lt (q+s) (show 0<stride by decide)
    omega
  let t := 16*((A+309-q)/16)
  refine ⟨t,m,by unfold t;omega,by unfold t;omega,by unfold t;omega,?_,?_⟩
  · change A+294≤q+t
    unfold t
    omega
  · change q+t≤A+309
    unfold t
    omega

theorem every_large_width {q : Nat} (lo : 4*stride+2000≤q) :
    ∃ t m, t%16=0 ∧ q≤2*t ∧ t≤q ∧
    ∀ b Y, Locked q b Y → SurvivesTo Y (3*q) → ¬PatternAt Y t m := by
  obtain ⟨t,m,a,l,h,u,v⟩ := placement q ((q+1)/2)
  refine ⟨t,m,a,by omega,by omega,?_⟩
  intro b Y k s pat
  exact moving (by omega) k a u (by omega) pat (survivesTo_mono (by omega) s)
#print axioms moving
#print axioms every_large_width
end Endpoint

namespace Endpoint
/-- Both exclusions in a single block. The word chosen for the first
158 ticks is unrestricted, as is the second. The conclusion only rules
out continuations described by one of the two explicit alternatives. -/
theorem combined_block (M N : Nat) (forecast : Nat → Nat → Bool) :
    ∃ Q L, M≤Q ∧ 293≤Q ∧ Q≤max (max M (4*stride+2000)) (16*N+300)+16*N ∧
      Q≤L ∧ L+158≤3*Q ∧
      ∀ p, p<16 → ∃ q t m, Q≤q ∧ q<Q+16 ∧ q%16=p ∧ t%16=0 ∧ q≤2*t ∧ t≤q ∧
        ∀ b Y, Locked q b Y → SurvivesTo Y (3*q) →
          ¬(PatternAt Y t m ∨ ∃ z, z<N ∧ Matches Y 158 L (forecast z)) := by
  let A := max (max M (4*stride+2000)) (16*N+300)
  obtain ⟨Q,l,h,out⟩ := clear_block (show 293≤A by unfold A;omega) N 16 forecast
  have bounds : M≤Q ∧ 4*stride+2000≤Q ∧ 16*N+300≤Q := by unfold A at l; omega
  refine ⟨Q,A+16*(N+1)+40,bounds.1,by omega,h,by omega,by omega,?_⟩
  intro p hp
  let q := Q+(p+16-Q%16)%16
  have r : Q≤q ∧ q<Q+16 ∧ q%16=p := by unfold q;omega
  obtain ⟨t,m,al,lt,ht,dead⟩ := every_large_width (q:=q) (by omega)
  refine ⟨q,t,m,r.1,r.2.1,r.2.2,al,lt,ht,?_⟩
  rintro b Y k s (pat|⟨z,hz,e⟩)
  · exact dead b Y k s pat
  · exact out q r.1 r.2.1 b Y k z hz e
#print axioms combined_block
end Endpoint

namespace Endpoint
/-- A fixed additive delay suffices if the unconstrained initial interval
only has to contain the entire second word. -/
theorem additive {q : Nat} (wide : 293≤q) :
    ∃ t m, t%16=0 ∧ 158≤t ∧ t≤stride+467 ∧
      ∀ b Y, Locked q b Y → SurvivesTo Y (q+2*stride+849) → ¬PatternAt Y t m := by
  obtain ⟨t,m,a,l,h,u,v⟩ := placement q 158
  refine ⟨t,m,a,l,by omega,?_⟩
  intro b Y k s pat
  exact moving wide k a u (by omega) pat (survivesTo_mono (by omega) s)
#print axioms additive
end Endpoint
