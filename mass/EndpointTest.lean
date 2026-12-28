import EndpointTotal
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins ResetCount Adjacent Frame80 FiniteTransfer
namespace Endpoint
set_option maxHeartbeats 4000000

def Missing158 (q b H : Nat) := ∀ Y : Nat, Y >>> q=b → Y.testBit 0=false →
  ∀ h∈reps, ∃ w∈words 158, ∀ x, Row (q+1641) h 158 Y H x → trace x 158≠w

theorem test_iff {q b H : Nat} (wide : 158≤q) (tip : b∈tips) (time : 11≤H) :
    Missing158 q b H ↔ ∀ Y : Nat, Y >>> q=b → ¬SurvivesTo Y H := by
  constructor
  · intro test Y band s
    have z : Y.testBit 0=false := startZero (by omega) s
    obtain ⟨h,head,all⟩ := (all_or_none wide tip band time z).mp s
    obtain ⟨w,m,n⟩ := test Y band z h head
    obtain ⟨x,r,e⟩ := all w m
    exact n x r e
  intro no Y band z h head
  have pos : 0<(words 158).length := Nat.lt_of_lt_of_le (by decide : 0<154603)
    (minimum (D:=158) (by decide) (by decide) (by decide)).1
  refine ⟨_,List.get_mem _ ⟨0,pos⟩,?_⟩
  rintro x ⟨_,_,m,s⟩ _
  have zero : (iter F (2*79) x).testBit 0=false := by change (iter F 158 x).testBit 0=false; rwa [m]
  have r : SurvivesTo (iter F 158 x) H := (survivesTo_shift_at_even_zero x 79 H s zero).1
  exact no Y band (m ▸ r)

theorem mass_iff : MassDiverges ↔ ∀ b∈tips, ∀ p, p<16 → ∀ M,
    ∃ q H, M≤q ∧ 158≤q ∧ q%16=p ∧ 11≤H ∧ Missing158 q b H := by
  constructor
  · intro md b tip p hp M
    let q := 16*M+160+p
    obtain ⟨H,ok⟩ := stabilize ((b+1)*2^q)
    have wide : 158≤q := by unfold q;omega
    refine ⟨q,H+11,by unfold q;omega,wide,by unfold q;omega,by omega,
      (test_iff wide tip (by omega)).mpr ?_⟩
    intro Y band s
    rw [Nat.shiftRight_eq_div_pow] at band
    have small : Y<(b+1)*2^q := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mp (by omega)
    obtain ⟨T,dead⟩ := finite_seeds_terminate_iff_mass_diverges.mpr md Y
    exact dead (ok Y small (survivesTo_mono (by omega) s) T)
  intro tests
  apply finite_seeds_terminate_iff_mass_diverges.mp
  intro y
  apply Classical.byContradiction
  intro bad
  have live : Immortal y := fun H => Classical.byContradiction (fun e => bad ⟨H,e⟩)
  obtain ⟨s,b,lo,hi,even,tip,a⟩ := phase (nonzero live)
  obtain ⟨q,H,l,wide,p,time,miss⟩ := tests b tip ((y.log2+s-1799)%16) (by omega) (y.log2+s)
  let t := q+1799-y.log2
  have band : iter F t y >>> q=b := by
    have f := a t (by unfold t;omega) (by unfold t;omega)
    rwa [show y.log2+t-1799=q by unfold t;omega] at f
  have f := force (nonzero live) (by unfold t;omega) (by unfold t;omega)
    (by unfold t;omega) band time (live _)
  obtain ⟨d,Z,n,_,_,_,pos,xs,_,len,all⟩ := nested wide tip time f
  cases xs with
  | nil => simp at len;omega
  | cons Y ys =>
    obtain ⟨e,_,ok,_⟩ := all Y (by simp)
    exact (test_iff wide tip time).mp miss Y e (survivesTo_mono (by omega) ok)
#print axioms test_iff
#print axioms mass_iff
end Endpoint
