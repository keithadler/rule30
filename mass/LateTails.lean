import SparseTails
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80
namespace Endpoint
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 4096

def phases := EndpointBand.band.map (fun x => x >>> 1865)
theorem stable : phases.all (fun x => decide (R x ∈ phases))=true := by decide +kernel

theorem at_tick {q b Y : Nat} (lock : Locked q b Y) (t : Nat) :
    iter F t Y >>> (q-135+t) ∈ phases := by
  rw [iter_F_shiftRight]
  induction t with
  | zero =>
    have h : deepTips.all (fun x => decide (x∈phases))=true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp h _ lock.2)
  | succ n ih =>
    rw [iterR_succ']
    exact of_decide_eq_true (List.all_eq_true.mp stable _ ih)

theorem all_phases (N : Nat) : separated phases N 14=true :=
  all_shifts (K:=120) (by decide +kernel) (by decide +kernel) N
#print axioms all_phases
end Endpoint
