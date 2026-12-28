import MissingHistory
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount
namespace Endpoint
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

def tips := [ChainBand.band[6]!,ChainBand.band[14]!]

theorem origins {b : Nat} (mem : b∈tips) :
    ∃ a∈ChainBand.band, a >>> 1700 ∈ Frame80.reps ∧ iterR 158 a=b := by
  have test : tips.all (fun v => ChainBand.band.any (fun u =>
      decide (u >>> 1700 ∈ Frame80.reps ∧ iterR 158 u=v)))=true := by decide +kernel
  obtain ⟨a,h,e⟩ := List.any_eq_true.mp (List.all_eq_true.mp test _ mem)
  exact ⟨a,h,of_decide_eq_true e⟩

theorem cycle {b : Nat} (mem : b∈tips) (n : Nat) : iterR (16*n) b=b := by
  have ok : tips.all (fun v => decide (iterR 16 v=v))=true := by decide +kernel
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 16*(n+1)=16*n+16 by omega,iterR_add,ih]
    exact of_decide_eq_true (List.all_eq_true.mp ok _ mem)

/-- There is an even shift below sixteen to one of two fixed phases. -/
theorem phase {y : Nat} (nz : y≠0) :
    ∃ s b, 17100≤s ∧ s≤17114 ∧ s%2=0 ∧ b∈tips ∧
      ∀ t, s≤t → t%16=s%16 → iter F t y >>> (y.log2+t-1799)=b := by
  have chk : ChainBand.band.all (fun v => (List.range 8).any fun r =>
      decide (iterR (2*r) v ∈ tips))=true := by decide +kernel
  have m := ChainBand.ready.2 y nz 17100 (y.log2+17100-1799) (by decide) (by omega)
  obtain ⟨r,hr,a⟩ := List.any_eq_true.mp (List.all_eq_true.mp chk _ m)
  rw [List.mem_range] at hr
  let s := 17100+2*r
  have e : iter F s y >>> (y.log2+s-1799) ∈ tips := by
    unfold s
    rw [iter_F_add,show y.log2+(17100+2*r)-1799=y.log2+17100-1799+2*r by omega,iter_F_shiftRight]
    exact of_decide_eq_true a
  refine ⟨s,_,by unfold s; omega,by unfold s; omega,by unfold s; omega,e,?_⟩
  intro t lo p
  have late : 17100≤s := by unfold s; omega
  rw [show y.log2+t-1799=y.log2+s-1799+16*((t-s)/16) by omega,
      show iter F t y=iter F (16*((t-s)/16)) (iter F s y) by rw [← iter_F_add]; congr 1; omega,
      iter_F_shiftRight,cycle e]

theorem lift {q Y b : Nat} (wide : 158≤q) (tip : b∈tips) (band : Y >>> q=b) :
    ∃ h∈Frame80.reps, Lift (q+1641) h 158 Y := by
  obtain ⟨a,mem,head,eq⟩ := origins tip
  refine ⟨_,head,extendBand (by omega) a mem rfl ?_⟩
  rwa [show q+1641-1799+158=q by omega,eq]

theorem all_or_none {q Y b H : Nat} (wide : 158≤q) (tip : b∈tips) (band : Y >>> q=b)
    (time : 11≤H) (z : Y.testBit 0=false) :
    SurvivesTo Y H ↔ ∃ h∈Frame80.reps, ∀ w∈words 158,
      ∃ x, Row (q+1641) h 158 Y H x ∧ trace x 158=w := by
  constructor
  · intro ok
    obtain ⟨h,head,l⟩ := lift wide tip band
    exact ⟨h,head,fun w mem => realized (by omega) head l (by omega) ok w (sound mem).1 (sound mem).2⟩
  rintro ⟨_,_,all⟩
  have pos : 0<(words 158).length := Nat.lt_of_lt_of_le (by decide : 0<154603)
    (minimum (D:=158) (by decide) (by decide) (by decide)).1
  obtain ⟨x,⟨_,_,m,s⟩,_⟩ := all _ (List.get_mem _ ⟨0,pos⟩)
  have zero : (iter F (2*79) x).testBit 0=false := by change (iter F 158 x).testBit 0=false; rwa [m]
  have r : SurvivesTo (iter F 158 x) H := (survivesTo_shift_at_even_zero x 79 H s zero).1
  rwa [m] at r
#print axioms phase
#print axioms all_or_none
end Endpoint
