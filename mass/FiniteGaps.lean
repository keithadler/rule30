import Coexist
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier MixedClock GapBalance FactorGrowth
namespace AbstractGaps
set_option maxHeartbeats 4000000

/-- Evaluate the two word tests at every reset where the elapsed-time
inequality permits a test. E is an arbitrary fixed initial height. -/
theorem simultaneous (E i s : Nat) (large : 4≤s)
    (eligible : E+GapBalance.start word 6 4 0 i≤2*s) :
    Rich (fun j => word (i+j)) (1301*s) (600*s) (651*s-50) ∧
    Swing (fun j => word (i+j)) s ∧ Pair (fun j => word (i+j)) 25 := by
  exact ⟨dense i s large,swing_shift i s large (by unfold GapBalance.start at eligible;omega),pairs i⟩

def history (i : Nat) : Nat → List Bool
  | 0 => []
  | n+1 => (if word i=0 then block6 else block10) ++ history (i+1) n

theorem legal (i n : Nat) : Blocks (history i n) ∧ 6*n≤(history i n).length := by
  induction n generalizing i with
  | zero => exact ⟨.empty,by simp⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (i+1)
    rw [history];split
    · exact ⟨.six a, by rw [List.length_append,show block6.length=6 by rfl];omega⟩
    exact ⟨.ten a,by rw [List.length_append,show block10.length=10 by rfl];omega⟩

theorem extract {y t i n : Nat} (obs :
    trace (iter F t y) (history i n ++ [false]).length=history i n ++ [false]) :
    ∀ j, j<n → tens y t j=word (i+j) := by
  induction n generalizing t i with
  | zero => intros;omega
  | succ n ih =>
    let v := history (i+1) n ++ [false]
    let w := if word i=0 then block6 else block10
    rw [history,List.append_assoc,List.length_append,trace_add] at obs
    have rest : trace (iter F (t+w.length) y) v.length=v := by
      rw [iter_F_add]
      exact List.append_inj_right obs (trace_length _ _)
    have r : (w++v)[6]?=some (readBit y (t+6)) := by
      have eq : trace (iter F t y) (w.length+v.length)=w++v := by rw [trace_add];exact obs
      have ll : 6<w.length+v.length := by
        unfold v w;rw [List.length_append];split <;>
          simp [block6,block10] <;> omega
      rw [← eq,List.getElem?_eq_getElem (by rw [trace_length];omega),trace_getElem _ _ _ ll,← reading]
      rfl
    have vz : v[0]?=some false := by
      unfold v
      cases n with
      | zero => rfl
      | succ n => rw [history];split <;> rfl
    have g : gap y t=w.length := by
      unfold gap
      by_cases h : word i=0
      · have z : readBit y (t+6)=false := by
          unfold w at r;rw [ite_eq_left h] at r
          exact Option.some.inj (r.symm.trans vz)
        rw [z];unfold w;rw [ite_eq_left h];rfl
      have z : readBit y (t+6)=true := by
        unfold w at r;rw [ite_eq_right h] at r;exact Option.some.inj r.symm
      rw [z];unfold w;rw [ite_eq_right h];rfl
    intro j hj
    cases j with
    | zero =>
      rw [tens,atGap,g,Nat.add_zero]
      have := binary i
      unfold w;split
      · rw [show block6.length=6 by rfl];simp;omega
      rw [show block10.length=10 by rfl];simp;omega
    | succ j =>
      have link : atGap y t 1=t+w.length := by rw [atGap,atGap,advance,g]
      rw [show j+1=1+j by omega,tens,joinGap,link,← Nat.add_assoc]
      exact ih rest j (by omega)

/-- The seed may depend on n. No claim of a single infinite survivor. -/
theorem finite (n : Nat) : ∃ y, SurvivesTo y (history 0 n ++ [false]).length ∧ ∀ j, j<n → tens y 0 j=word j := by
  let v := history 0 n ++ [false]
  let y := seedOfTrace v
  have tr : trace y v.length=v := (seedOfTrace_spec v).2
  obtain ⟨ok,_⟩ := legal 0 n
  refine ⟨y,?_,fun j h => ?_⟩
  · change SurvivesTo y v.length
    unfold SurvivesTo
    rw [tr]
    exact (OddDescent.glue _ ok [false] (by decide) (by decide)).1
  simpa using extract (t:=0) (i:=0) (y:=y) (n:=n) tr j h
#print axioms simultaneous
#print axioms finite
end AbstractGaps
