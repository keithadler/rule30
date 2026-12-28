import CountLift
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint
namespace CountLift
set_option maxHeartbeats 4000000

/-- At a prescribed cut, fixing the entire suffix fixes the intermediate
row. Every prefix reaches that very row, regardless of its legality. -/
theorem split {i h a d Z : Nat} (l : Lift i h (a+d) Z)
    (v : Word) (len : v.length=d) :
    ∃ Y, trace Y d=v ∧ iter F d Y=Z ∧ Lift i h a Y := by
  have lift (u : Word) (e : u.length=a) :
      ∃ x, trace x a=u ∧ trace (iter F a x) d=v ∧ iter F d (iter F a x)=Z ∧
        x >>> (i-99)=h := by
    obtain ⟨x,t,m,p⟩ := l (u++v) (by rw [List.length_append,e,len])
    rw [trace_add] at t
    rw [iter_F_add] at m
    exact ⟨x,List.append_inj_left t (by rw [trace_length,e]),
      List.append_inj_right t (by rw [trace_length,e]),m,p⟩
  obtain ⟨x,_,t,m,_⟩ := lift (List.replicate a false) (by simp)
  refine ⟨_,t,m,?_⟩
  intro u e
  obtain ⟨y,r,k,z,p⟩ := lift u e
  exact ⟨y,r,(iter_F_and_trace_injective_on_seeds.2 d _ _).mp
    ⟨z.trans m.symm,k.trans t.symm⟩,p⟩

def Group (i h a d Z Y : Nat) :=
  iter F d Y=Z ∧ Immortal Y ∧ Batch (Permanent i h a Y) (tally a)

theorem groups {i h a d Z : Nat} (wide : 99≤i) (head : h∈reps)
    (l : Lift i h (a+d) Z) (live : Immortal Z) :
    Batch (Group i h a d Z) (tally d) := by
  apply collect (obs:=fun Y => trace Y d) (unique d)
  intro v mem
  obtain ⟨legal,len⟩ := sound mem
  obtain ⟨Y,t,m,p⟩ := split l v len
  have ok : Immortal Y := by
    intro H
    apply survivesTo_mono (show H≤d+(H+1) by omega)
    unfold SurvivesTo
    rw [trace_add,t,m]
    exact (OddDescent.glue v legal _ (live _) (by simp [trace])).1
  exact ⟨Y,⟨m,ok,all_live wide head p ok⟩,t⟩

theorem group_cap {i h a d Z n : Nat} (live : Immortal Z)
    (b : Batch (Group i h a d Z) n) : n≤tally d :=
  cap b (fun _ p => ⟨p.2.1 _,p.1⟩) (startZero (by decide : 0<1) (live 1))

theorem disjoint {i h a X Y x : Nat} (ne : X≠Y)
    (p : Permanent i h a X x) (q : Permanent i h a Y x) : False :=
  ne (p.2.2.1.symm.trans q.2.2.1)

def FiniteGroup (i h a d Z H Y : Nat) :=
  iter F d Y=Z ∧ SurvivesTo Y (d+H) ∧ Full i h a Y (d+H)

theorem finite_groups {i h a d Z H : Nat} (wide : 99≤i) (head : h∈reps)
    (l : Lift i h (a+d) Z) (pos : 1≤H) (live : SurvivesTo Z H) :
    Batch (FiniteGroup i h a d Z H) (tally d) := by
  apply collect (obs:=fun Y => trace Y d) (unique d)
  intro v mem
  obtain ⟨legal,len⟩ := sound mem
  obtain ⟨Y,t,m,p⟩ := split l v len
  have ok : SurvivesTo Y (d+H) := by
    unfold SurvivesTo
    rw [trace_add,t,m]
    exact (OddDescent.glue v legal _ live (by intro e;have := trace_length Z H;rw [e,List.length_nil] at this;omega)).1
  exact ⟨Y,⟨m,ok,full wide head p (by omega) ok⟩,t⟩
#print axioms groups
#print axioms finite_groups
end CountLift
