import SharedPair
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier Endpoint Continuation MixedClock Frame80 MarkerLift
namespace GapBalance
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 8192

/-- Any whole-gap middle word fits. The initial ten is followed by the middle,
then the fixed pair. We only need the first 41 observations of the final 44. -/
theorem plant_pair {p m b : Nat} (hp : p<16) (tip : b∈tips) (u : Word) (hu : Blocks u)
    (room : 10+u.length+41≤free p m) :
    ∃ Z, Z >>> MarkerLift.width p m=Continuation.marker b ∧ trace Z 26=fixedWord ∧
      SurvivesTo (iter F 26 Z) (free p m) ∧
      trace (iter F 26 Z) (10+u.length)=block10++u ∧
      Shared (iter F 26 Z) (10+u.length) ∧
      Mixed (iter F 26 Z) (run (m+1)) (10+u.length) := by
  let n := free p m
  let a := 10+u.length
  obtain ⟨w,hw,len,_⟩ := fill_even (n:=2*(n+11)) (by omega) (by omega)
  let v := (block10++u)++(motif++(w++[false]))
  have l : (block10++u).length=a := by rw [List.length_append];rfl
  have big : n≤v.length := by
    unfold v
    rw [List.length_append,l,List.length_append,motif_ok.2,List.length_append,len];omega
  let T := seedOfTrace v
  have tr : trace T v.length=v := (seedOfTrace_spec v).2
  have ok : SurvivesTo T v.length := by
    unfold SurvivesTo
    rw [tr]
    have h := OddDescent.glue _ hw [false] (by decide) (by decide)
    have k := OddDescent.glue _ motif_ok.1 _ h.1 h.2
    exact (OddDescent.glue _ (.ten hu) _ k.1 k.2).1
  let Z := row p m b (trace T n)
  let Y := iter F 26 Z
  obtain ⟨head,fixed,rest⟩ := construct (b:=b) hp (trace_length T (free p m))
  have past : trace Y n=trace T n := rest
  have live : SurvivesTo Y n := by
    unfold SurvivesTo
    rw [past]
    exact survivesTo_mono big ok
  have short : a+41≤n := room
  have e : trace Y a=block10++u ∧ trace (iter F a Y) 41=motif.take 41 := by
    have kt : trace Y (a+41)=v.take (a+41) := by
      rw [← trace_take Y _ _ short,past,trace_take _ _ _ short,
        ← trace_take T (a+41) v.length (by omega),tr]
    unfold v at kt
    rw [trace_add,List.take_append,l, List.take_of_length_le (by omega :
        (block10++u).length≤a+41),Nat.add_sub_cancel_left,
        List.take_append_of_le_length (by rw [motif_ok.2];omega :
          (41:Nat)≤motif.length)] at kt
    exact ⟨List.append_inj_left kt (by rw [trace_length,l]),
      List.append_inj_right kt (by rw [trace_length,l])⟩
  have h := motif_shared e.2
  have large : a≤Y.log2 := by
    have nz : Y≠0 := by
      intro eq
      have k := survivesTo_mono (by omega : 2≤n) live
      rw [eq] at k
      exact (by decide +kernel : ¬SurvivesTo 0 2) k
    have edge : Y >>> (MarkerLift.width p m+26)≠0 := by
      have c : tips.all (fun x => decide (iterR 26 (Continuation.marker x)≠0))=true := by decide +kernel
      unfold Y Z
      rw [iter_F_shiftRight,head]
      exact of_decide_eq_true (List.all_eq_true.mp c _ tip)
    apply Nat.le_of_not_gt
    intro lt
    apply edge
    rw [Nat.shiftRight_eq_div_pow]
    apply Nat.div_eq_of_lt
    rw [← Nat.log2_lt nz]
    unfold n free at short
    omega
  have every (t : Nat) (le : t≤a) (z : readBit Y t=false) : Required Y t :=
    share le z (survivesTo_mono (by omega) live) h large
  refine ⟨Z,head,fixed,live,e.1,h,?_⟩
  have first : trace Y 10=block10 := by
    rw [← trace_take Y 10 a (by unfold a;omega),e.1,List.take_append,
      show block10.length=10 by rfl,Nat.sub_self,List.take_zero,
      List.append_nil,List.take_of_length_le (by decide : block10.length≤10)]
  have get (i : Nat) (lt : i<10) : block10[i]?=some (readBit Y i) := by
    rw [← first,List.getElem?_eq_getElem (by rw [trace_length];omega),trace_getElem _ _ _ lt];rfl
  have z : readBit Y 0=false := Option.some.inj (get 0 (by decide)).symm
  have o : readBit Y 6=true := Option.some.inj (get 6 (by decide)).symm
  have g : gap Y 0=10 := by unfold gap;rw [show 0+6=6 by decide,o];rfl
  have s := reset (survivesTo_mono (by omega) live) z
  rw [g] at s
  refine ⟨0,by unfold run;omega,z,g,?_,s,every _ (by unfold a;omega) s,
      fun t _ le => every t le⟩
  intro i lt
  have c : (List.range 6).all (fun j => decide (block10[j]?=some (Repeat84.clock j)))=true := by decide
  have r := of_decide_eq_true (List.all_eq_true.mp c _ (List.mem_range.mpr lt))
  rwa [get _ (by omega),Option.some.injEq] at r

/-- The palindromic filter cannot reject the whole table before this horizon.
H counts observations from Y, after the fixed 26 observations of Z. -/
theorem pair_floor {p m b H : Nat} (hp : p<16) (tip : b∈tips)
    (test : Exclude p m b H) : free p m ≤ H+40 := by
  apply Nat.le_of_not_gt
  intro bad
  let n := free p m
  have low : 300≤n := by
    have := bounds p m hp
    unfold n free;omega
  obtain ⟨u,hu,len,_⟩ := fill_even (n:=2*((n-51)/2)) (by omega) (by omega)
  have room : 10+u.length+41≤free p m := by change _≤n;omega
  obtain ⟨Z,head,fixed,live,_,_,j,lt,z,g,c,close,req,all⟩ := plant_pair hp tip u hu room
  apply test Z head fixed _ (survivesTo_mono (by omega) live)
  refine ⟨j,lt,z,g,c,close,req,?_⟩
  intro t lo hi reset
  have even : t%2=0 := by
    by_cases e : t%2=0
    · exact e
    have k := odd_read (h:=t) (by omega) (survivesTo_mono (by omega) live)
    rw [reset] at k
    contradiction
  exact all t lo (by unfold n at *;omega) reset
#print axioms plant_pair
#print axioms pair_floor
end GapBalance
