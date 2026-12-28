import ChainCut
import ChainLift
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Adjacent MixedClock
namespace Frame80

/-- Every even length from sixteen onward can be filled by legal gaps. -/
theorem fill_even {n : Nat} (lo : 16≤n) (even : n%2=0) :
    ∃ b, Blocks b ∧ b.length=n ∧ b.take 6=block6 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n<22
    · rcases (show n=16 ∨ n=18 ∨ n=20 by omega) with rfl|rfl|rfl
      · exact ⟨_,.six (.ten .empty),rfl,rfl⟩
      · exact ⟨_,.six (.six (.six .empty)),rfl,rfl⟩
      · exact ⟨_,.ten (.ten .empty),rfl,rfl⟩
    obtain ⟨b,h,l,_⟩ := ih (n-6) (by omega) (by omega) (by omega)
    exact ⟨_,.six h,by rw [List.length_append,l,show block6.length=6 by rfl]; omega,rfl⟩

def short3 := block6++(block6++block6)

theorem face {x z r : Nat} {p v : List Bool} (lo : 12≤r) (len : p.length=r-6)
    (tx : trace x (r+12+v.length)=p++(short3++v))
    (tz : trace z (r+4+v.length)=p++(block10++v))
    (sync : iter F (r+12+v.length) x=iter F (r+4+v.length) z) :
    SplitAt x z r ∧ meet8 x z (r-1) := by
  have first := trace_take x (r+1) (r+12+v.length) (by omega)
  have second := trace_take z (r+1) (r+4+v.length) (by omega)
  rw [tx,List.take_append,len,List.take_of_length_le (by omega : p.length≤r+1),
    show r+1-(r-6)=7 by omega] at first
  rw [tz,List.take_append,len,List.take_of_length_le (by omega : p.length≤r+1),
    show r+1-(r-6)=7 by omega] at second
  change p++(block6++[false])=trace x (r+1) at first
  change p++(block6++[true])=trace z (r+1) at second
  rw [← List.append_assoc,trace_add x r,trace] at first
  rw [← List.append_assoc,trace_add z r,trace] at second
  have l : (p++block6).length=(trace x r).length := by
    rw [List.length_append,len,trace_length,show block6.length=6 by rfl]; omega
  have l' : (p++block6).length=(trace z r).length := by rwa [trace_length,← trace_length x r]
  constructor
  · apply spatial
    · exact (List.append_inj_left first l).symm.trans (List.append_inj_left second l')
    have a := List.append_inj_right first l
    have b := List.append_inj_right second l'
    simp only [List.cons.injEq] at a b
    exact fun eq => Bool.false_ne_true (a.1.trans (eq.trans b.1.symm))
  unfold meet8
  apply (iter_F_and_trace_injective_on_seeds.2 (5+v.length) _ _).mp
  constructor
  · rw [← iter_F_add,← iter_F_add,show r-1+8+(5+v.length)=r+12+v.length by omega,
        show r-1+(5+v.length)=r+4+v.length by omega,sync]
  have endX : trace (iter F (r-1+8) x) (5+v.length) =
      (p++(short3++v)).drop (r-1+8) := by
    rw [← tx,show r+12+v.length=r-1+8+(5+v.length) by omega,trace_add x (r-1+8),List.drop_append,
        List.drop_eq_nil_of_le (by rw [trace_length];omega)]
    simp [trace_length]
  have endZ : trace (iter F (r-1) z) (5+v.length) =
      (p++(block10++v)).drop (r-1) := by
    rw [← tz,show r+4+v.length=r-1+(5+v.length) by omega,trace_add z (r-1),List.drop_append,
        List.drop_eq_nil_of_le (by rw [trace_length];omega)]
    simp [trace_length]
  rw [endX,endZ,show r-1+8=p.length+13 by omega,show r-1=p.length+5 by omega,
      List.drop_length_add_append,List.drop_length_add_append]
  rfl
end Frame80
