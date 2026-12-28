import ChainPrefix
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Frame80 MixedClock Adjacent
namespace ChainPrefix
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

def line (p : List Bool) := trace code 74 ++ p ++ [false]
def Node (i h x H : Nat) (p : List Bool) :=
  FrameTo i h code x H ∧ trace x (75+p.length)=line p

def Square (i h H : Nat) :=
  ∃ x y z w,
    Node i h x H a ∧ Node (i+8) h y H b ∧ Node (i+16) h z H c ∧ Node (i+24) h w H d ∧
    SplitAt x z 108 ∧ SplitAt y w 100 ∧
    iter F 114 x=iter F 98 z ∧ iter F 114 y=iter F 98 w ∧
    iter F 118 x=iter F 110 y

private theorem extract_node {i h D Y : Nat} (wide : 99≤i) (head : h∈reps)
    (all : Fan i h D Y) (u : Nat) (hu : u≤3) (p f : List Bool) (hp : Blocks p)
    (first : p.take 6=block6) (lp : 16≤p.length) (hf : Blocks f)
    (lf : f.take 6=block6) (len : 74+p.length+f.length+8*u=D) (H : Nat) :
    ∃ x, Node (i+8*u) h x H p ∧ trace (iter F (75+p.length) x) (f.length-1)=f.drop 1 ∧ iter F (74+p.length+f.length) x=Y := by
  have mem : code∈Odd80.codes := by decide +kernel
  obtain ⟨w,hw,lw,init⟩ := Odd80.init mem
  obtain ⟨x,tr,m,top,ix⟩ := all u hu _ _ hw lw (Odd80.combine hp hf)
    (by rw [List.length_append]; omega)
  have take : (p++f).take 6=block6 := by
    rw [List.take_append,show 6-p.length=0 by omega,first]; simp
  have fx := framed_of_prefix (k:=i+8*u) (d:=74+(p++f).length)
    (by omega) head top ix mem (by rw [List.length_append]; omega) lw init take
    (by simpa [past,List.append_assoc] using tr)
  have pre : trace code 74=past w := by
    rw [← trace_take code 74 80 (by decide),init,List.take_append,lw,
        List.take_of_length_le (by omega : (past w).length≤74)]
    simp
  have one : f.take 1=[false] := by
    have l := congrArg (List.take 1) lf
    rw [List.take_take] at l
    exact l
  have pos : 1≤f.length := by
    have := congrArg List.length one
    rw [List.length_take,List.length_cons] at this
    omega
  refine ⟨x,⟨⟨fx.1,fx.2.1,fx.2.2.1,fx.2.2.2.1,ix H⟩,?_⟩,?_,?_⟩
  · rw [← trace_take x (75+p.length) (74+(p++f).length) (by rw [List.length_append]; omega),
       tr,← List.append_assoc,List.take_append,List.length_append,lw,
       List.take_of_length_le (by rw [List.length_append,lw]; omega : (past w++p).length≤75+p.length),
       show 75+p.length-(74+p.length)=1 by omega,one,line,pre]
  · rw [List.length_append,← Nat.add_assoc,trace_add,← List.append_assoc] at tr
    have r := List.append_inj_right tr (by rw [trace_length,List.length_append,lw])
    rw [← r,show 75+p.length=74+p.length+1 by omega,iter_F_add]
    conv => rhs; rw [← Nat.add_sub_of_le pos,trace_add,List.drop_append,
      List.drop_eq_nil_of_le (by rw [trace_length];omega),trace_length]
    simp [trace_length]
  · rwa [Nat.add_assoc 74,← List.length_append]

private theorem join_from {x z X Z l m : Nat} {u v : List Bool}
    (a : trace x X=u) (b : trace z Z=v) (lo : l<X) (hi : m<Z)
    (size : X-l=Z-m) (equal : u.drop l=v.drop m)
    (e : iter F X x=iter F Z z) : iter F l x=iter F m z := by
  apply (iter_F_and_trace_injective_on_seeds.2 (X-l) _ _).mp
  constructor
  · rw [← iter_F_add,Nat.add_sub_of_le (by omega),size,← iter_F_add,
        Nat.add_sub_of_le (by omega),e]
  have tail (y T j : Nat) (le : j≤T) :
      (trace y T).drop j=trace (iter F j y) (T-j) := by
    conv => lhs; rw [← Nat.add_sub_of_le le,trace_add,List.drop_append,
      List.drop_eq_nil_of_le (by rw [trace_length]; omega),trace_length]
    simp
  rw [← a,← b,tail _ _ _ (by omega),tail _ _ _ (by omega),← size] at equal
  exact equal

private theorem diff_from {x z X Z r : Nat} {u v : List Bool}
    (a : trace x X=u) (b : trace z Z=v) (lo : r<X) (hi : r<Z)
    (equal : u.take r=v.take r) (diff : u[r]?≠v[r]?) : SplitAt x z r := by
  apply spatial
  · rwa [← a,← b,trace_take _ _ _ (by omega),trace_take _ _ _ (by omega)] at equal
  rw [← a,← b,List.getElem?_eq_getElem (by rw [trace_length]; omega),
      List.getElem?_eq_getElem (by rw [trace_length]; omega),
      trace_getElem _ _ _ lo,trace_getElem _ _ _ hi] at diff
  exact fun e => diff (congrArg some e)

theorem square {i h D Y : Nat} (wide : 99≤i) (head : h∈reps)
    (lo : 150≤D) (even : D%2=0) (all : Fan i h D Y) (H : Nat) :
    Square i h H := by
  obtain ⟨f,hf,lf,take⟩ := fill_even (n:=D-134) (by omega) (by omega)
  obtain ⟨x,ax,tx,mx⟩ := extract_node wide head all 0 (by decide) a f
    (.six (.six (.six (.ten (.six (.ten (.ten (.six .empty)))))))) rfl (by decide)
    hf take (by rw [show a.length=60 by rfl]; omega) H
  obtain ⟨y,ay,ty,my⟩ := extract_node wide head all 1 (by decide) b f
    (.ten (.ten (.six (.ten (.ten (.six .empty)))))) rfl (by decide)
    hf take (by rw [show b.length=52 by rfl]; omega) H
  obtain ⟨z,az,tz,mz⟩ := extract_node wide head all 2 (by decide) c f
    (.six (.six (.six (.ten (.ten (.six .empty)))))) rfl (by decide)
    hf take (by rw [show c.length=44 by rfl]; omega) H
  obtain ⟨w,aw,tw,mw⟩ := extract_node wide head all 3 (by decide) d f
    (.ten (.ten (.ten (.six .empty)))) rfl (by decide)
    hf take (by rw [show d.length=36 by rfl]; omega) H
  have endAt {x : Nat} {p : List Bool} (m : iter F (74+p.length+f.length) x=Y) :
      iter F ((75+p.length)+(f.length-1)) x=Y := by
    rwa [show 75+p.length+(f.length-1)=74+p.length+f.length by omega]
  have later {x z : Nat} {p q : List Bool}
      (tx : trace (iter F (75+p.length) x) (f.length-1)=f.drop 1)
      (tz : trace (iter F (75+q.length) z) (f.length-1)=f.drop 1)
      (ex : iter F (74+p.length+f.length) x=Y) (ez : iter F (74+q.length+f.length) z=Y) :
      iter F (75+p.length) x=iter F (75+q.length) z := by
    apply (iter_F_and_trace_injective_on_seeds.2 (f.length-1) _ _).mp
    rw [← iter_F_add,← iter_F_add,endAt (p:=p) ex,endAt (p:=q) ez]
    exact ⟨rfl,tx.trans tz.symm⟩
  refine ⟨x,y,z,w,ax,ay,az,aw,?_,?_,?_,?_,?_⟩
  · exact diff_from ax.2 az.2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact diff_from ay.2 aw.2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact join_from ax.2 az.2 (by decide) (by decide) (by decide) (by decide +kernel)
      (later (p:=a) (q:=c) tx tz mx mz)
  · exact join_from ay.2 aw.2 (by decide) (by decide) (by decide) (by decide +kernel)
      (later (p:=b) (q:=d) ty tw my mw)
  · exact join_from ax.2 ay.2 (by decide) (by decide) (by decide) (by decide +kernel)
      (later (p:=a) (q:=b) tx ty mx my)
#print axioms square
end ChainPrefix
