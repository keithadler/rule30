import SquareScreen
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Frame80 MixedClock Adjacent
namespace FiniteRun

def lead (n : Nat) := if n%2=0 then block6 else block10
def delay (n : Nat) := if n%2=0 then 94 else 92
def span (n : Nat) := 100+8*n-delay n

def run (tail : List Bool) : Nat → List Bool
  | 0 => block6++(block10++(block10++tail))
  | n+1 => lead (n+1)++run tail n

theorem legal {tail : List Bool} (ok : Blocks tail) (n : Nat) :
    Blocks (run tail n) := by
  induction n with
  | zero => exact .six (.ten (.ten ok))
  | succ n ih =>
    rw [run,lead]
    split
    · exact .six ih
    exact .ten ih

theorem delay_range (n : Nat) : 92≤delay n ∧ delay n≤94 ∧ delay n%2=0 := by
  unfold delay; split <;> decide

theorem tick (n : Nat) :
    delay (n+1)+(lead (n+1)).length=8+delay n ∧
    span (n+1)=(lead (n+1)).length+span n := by
  unfold span delay lead
  simp only [apply_ite List.length,show block6.length=6 by rfl,show block10.length=10 by rfl]
  split <;> split <;> omega

theorem suffix (tail : List Bool) (n u : Nat) (le : u≤n) :
    ∃ p, p.length+delay n=8*u+delay (n-u) ∧ run tail n=p++run tail (n-u) := by
  induction n generalizing u with
  | zero =>
    have : u=0 := by omega
    subst u; exact ⟨[],by simp,by simp⟩
  | succ n ih =>
    cases u with
    | zero => exact ⟨[],by simp,by simp⟩
    | succ u =>
      obtain ⟨p,l,h⟩ := ih u (by omega)
      refine ⟨lead (n+1)++p,?_,?_⟩
      · rw [List.length_append,Nat.succ_sub_succ_eq_sub]
        have := (tick n).1
        omega
      rw [run,h,List.append_assoc,Nat.succ_sub_succ_eq_sub]

theorem fork (tail : List Bool) (n : Nat) :
    ∃ p q a b, p.length=span n ∧ q.length=16 ∧
      run tail n=p++(false::a) ∧ run tail n=q++(p++(true::b)) := by
  induction n with
  | zero =>
    exact ⟨block6,block6++block10,List.replicate 9 true++(block10++tail),
      List.replicate 3 true++tail,rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨p,q,a,b,l,f,h,g⟩ := ih
    have e : (run tail (n+1)).drop 16=lead (n+1)++(run tail n).drop 16 := by
      cases n with
      | zero => rfl
      | succ n =>
        have per : lead (n+2)=lead n := by unfold lead; rw [show (n+2)%2=n%2 by omega]
        have lr : (lead (n+2)++lead (n+1)).length=16 := by
          rw [List.length_append,per]
          unfold lead
          split <;> split <;> first | rfl | omega
        have dr : (run tail (n+2)).drop 16=run tail n := by
          rw [run,run,← List.append_assoc,← lr,List.drop_append_length]
        rw [dr,per]
        cases n with
        | zero => rfl
        | succ n =>
          have lr' : (lead (n+2)++lead (n+1)).length=16 := by
            rw [List.length_append]
            unfold lead
            split <;> split <;> first | rfl | omega
          have dr' : (run tail (n+2)).drop 16=run tail n := by
            rw [run,run,← List.append_assoc,← lr',List.drop_append_length]
          rw [dr',run]
    have long : 16≤(run tail (n+1)).length := by
      rw [run,g,List.length_append,List.length_append]; omega
    refine ⟨lead (n+1)++p,(run tail (n+1)).take 16,a,b,?_,?_,?_,?_⟩
    · rw [List.length_append,l,(tick n).2]
    · rw [List.length_take]; omega
    · rw [run,h,List.append_assoc]
    have r : (run tail n).drop 16=p++(true::b) := by
      rw [g,← f,List.drop_append_length]
    rw [List.append_assoc,← r,← e,List.take_append_drop]
end FiniteRun
