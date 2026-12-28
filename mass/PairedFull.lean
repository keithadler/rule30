import PairedSharp
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint SecondTen
open FiniteTransfer WaveReturn
namespace Paired
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

def prefix182 (a : Bool) := if a then pairWord true else pairWord false ++ block6

theorem valid (a : Bool) : Blocks (prefix182 a) ∧ (prefix182 a).length=182 := by
  refine ⟨?_,by cases a <;> decide +kernel⟩
  cases a
  · exact Odd80.combine (Odd80.combine (blocks 26) (.ten (.ten .empty))) (.six .empty)
  · exact Odd80.combine (blocks 26) (.ten (.six (.ten .empty)))

def Full (q b Z : Nat) := ∀ u : Word, Blocks u → u.length=182 →
  ∃ y, Locked (q+135) b y ∧ trace y 182=u ∧ iter F 182 y=Z

theorem full {y t q b : Nat} (live : Immortal y) (late : 19025≤t)
    (even : t%2=0) (width : q+135+1799=y.log2+t)
    (band : iter F t y >>> (q+135)=b) (tip : b∈tips) :
    ∃ Z, Immortal Z ∧ Full q b Z := by
  obtain ⟨d,U,lo,hi,e,s,_,all⟩ := SecondTen.common live late even width band tip
  obtain ⟨v,hv,len,_⟩ := fill_even (n:=d-182) (by omega) (by omega)
  have lift (u : Word) (l : u.length=182) :
      ∃ Y, Locked (q+135) b Y ∧ trace Y 182=u ∧
        iter F (d-182) (iter F 182 Y)=U ∧ trace (iter F 182 Y) (d-182)=v := by
    obtain ⟨Y,tr,m,h⟩ := all (u++v) (by rw [List.length_append,len,l];omega)
    have g := congrArg (List.take 182) tr
    rw [trace_take _ _ _ (by omega),List.take_append,l,Nat.sub_self,List.take_zero,List.append_nil,
      List.take_of_length_le (by omega : u.length≤182)] at g
    have eq : 182+(d-182)=d := by omega
    refine ⟨Y,h,g,by rw [← iter_F_add,eq,m],?_⟩
    apply List.append_cancel_left (as:=u)
    conv => lhs; lhs; rw [← g]
    rw [← trace_add,eq,tr]
  obtain ⟨X,_,_,meet,hist⟩ := lift _ (valid true).2
  let Z := iter F 182 X
  refine ⟨Z,?_,?_⟩
  · intro H
    apply survivesTo_mono (show H≤d-182+(H+1) by omega)
    unfold SurvivesTo Z
    rw [trace_add,hist,meet]
    exact (OddDescent.glue _ hv _ (s _) (by simp [trace])).1
  intro u _ l
  obtain ⟨Y,h,tr,m,k⟩ := lift u l
  exact ⟨Y,h,tr,(iter_F_and_trace_injective_on_seeds.2 (d-182) _ _).mp
    ⟨m.trans meet.symm,k.trans hist.symm⟩⟩

theorem synchronized {x y : Nat} (l : trace x 182=prefix182 false)
    (r : trace y 182=prefix182 true) (eq : iter F 182 x=iter F 182 y) :
    x≠y ∧ iter F 176 x≠iter F 176 y ∧ iter F 177 x=iter F 177 y := by
  have tail (i : Nat) (hi : i≤182) (z : Nat) :
      trace (iter F i z) (182-i)=(trace z 182).drop i := by
    conv => rhs;rw [← Nat.add_sub_of_le hi,trace_add,List.drop_append_of_le_length
      (by rw [trace_length];omega),List.drop_eq_nil_of_le (by rw [trace_length];omega),List.nil_append]
  have ne : iter F 176 x≠iter F 176 y := by
    intro h
    have u := tail 176 (by decide) x
    rw [l,h,tail 176 (by decide) y,r] at u
    exact (by decide +kernel : (prefix182 true).drop 176≠(prefix182 false).drop 176) u
  refine ⟨fun e => ne (congrArg (iter F 176) e),ne,?_⟩
  apply (iter_F_and_trace_injective_on_seeds.2 (182-177) _ _).mp
  constructor
  · rw [← iter_F_add,← iter_F_add]; exact eq
  rw [tail 177 (by decide),tail 177 (by decide),l,r]
  decide +kernel

#print axioms full
#print axioms synchronized
end Paired
