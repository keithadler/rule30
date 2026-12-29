import TileCode
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier Repeat84 MixedClock
namespace CountLift.Header.Spatial.Tiles

def phase (r m : Nat) := cycleAt r (32-m%32)

theorem lap {r : Nat} (lt : r<84) (six : r%6=0) (n : Nat) :
    cycleAt r (32+n)=cycleAt r n := by
  induction n with
  | zero => exact (of_decide_eq_true (checked lt six)).2.2.1
  | succ n ih => rw [←Nat.add_assoc,cycleAt,ih,cycleAt]

theorem orbitEq (r n m : Nat) :
    iter next m (cycleAt r n)%2^(r+10)=cycleAt r (n+m)%2^(r+10) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iter,←Nat.add_assoc,cycleAt,Nat.mod_mod]
    exact next_congr ih

theorem back {r : Nat} (lt : r<84) (six : r%6=0) (m : Nat) :
    iter next m (phase r m)%2^(r+10)=baseRow r%2^(r+10) := by
  have many (n : Nat) : cycleAt r (32*n)=baseRow r := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.mul_succ,Nat.add_comm,lap lt six,ih]
  rw [phase,orbitEq,show 32-m%32+m=32*(m/32+1) by omega,many]

theorem tail {r : Nat} (lt : r<84) (six : r%6=0) (m : Nat) :
    trace (iter F (84*m) (rep wave (m+1) (phase r m))) (78+r+16)=
      trace (rep wave 2 0) (78+r) ++ (block10++block6) := by
  have h := of_decide_eq_true (checked lt six)
  have a := rep_congr wave _ _ 1 _ (back lt six m)
  rw [show 84*1+(r+10)=78+r+16 by omega] at a
  rw [WaveReturn.evolve,(trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mpr a,
    trace_add,h.1,h.2.1]

theorem encode {r : Nat} (lt : r<84) (six : r%6=0) (m : Nat) :
    rep wave (m+1) (phase r m)%2^(84*m+(78+r)+16)=signature (84*m+(78+r)) := by
  let Y := rep wave (m+1) (phase r m)
  have h := tail lt six m
  change trace (iter F (84*m) Y) (78+r+16)=_ at h
  rw [trace_add] at h
  have a : trace (iter F (84*m) Y) (78+r)=trace (rep wave 2 0) (78+r) := by
    have g := congrArg (List.take (78+r)) h
    simp only [List.take_append_of_le_length (by rw [trace_length];omega :
      78+r≤(trace (iter F (84*m) Y) (78+r)).length),
      List.take_append_of_le_length (by rw [trace_length];omega :
      78+r≤(trace (rep wave 2 0) (78+r)).length)] at g
    simpa [List.take_of_length_le,trace_length] using g
  rw [a] at h
  apply (signature_iff _ _).mpr
  refine ⟨?_,by rw [iter_F_add];exact List.append_cancel_left h⟩
  intro i hi
  by_cases l : i<84*m
  · exact wave_read _ _ _ (by omega)
  let j := i-84*m
  have hj : j<78+r := by unfold j;omega
  have g := congrArg (fun w : List Bool => w[j]?) a
  simp only [List.getElem?_eq_getElem (by rw [trace_length];omega :
    j<(trace (iter F (84*m) Y) (78+r)).length),
    List.getElem?_eq_getElem (by rw [trace_length];omega :
    j<(trace (rep wave 2 0) (78+r)).length),
    trace_getElem _ _ _ hj,Option.some.injEq] at g
  change readBit (iter F (84*m) Y) j = readBit (rep wave 2 0) j at g
  rw [reading,show 84*m+j=i by unfold j;omega,wave_read 1 0 j (by omega)] at g
  exact g.trans (by unfold clock j;rw [show (i-84*m)%6=i%6 by omega])
#print axioms encode
end CountLift.Header.Spatial.Tiles
