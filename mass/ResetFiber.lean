import ResetCount
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Frame80 MixedClock Adjacent
namespace ResetCount

theorem toBlocks {x t n : Nat} (ok : SurvivesTo x (t+n+11))
    (a : readBit x t=false) (b : readBit x (t+n)=false) :
    Blocks (trace (iter F t x) n) := by
  induction n using Nat.strongRecOn generalizing t with
  | ind n ih =>
    by_cases e : n=0
    · subst n; exact .empty
    have live := survivesTo_mono (show t+11≤_ by omega) ok
    have l : gap x t≤n := by
      apply Classical.byContradiction
      intro h
      have := gap_spec live a n (by omega)
      rw [b,decide_eq_true (by omega : 0<n ∧ n<gap x t)] at this
      contradiction
    have g := sizeGap x t
    have later := ih (n-gap x t) (by omega) (t:=t+gap x t)
      (by rwa [show t+gap x t+(n-gap x t)=t+n by omega]) (reset live a)
      (by rwa [show t+gap x t+(n-gap x t)=t+n by omega])
    have first : trace (iter F t x) (gap x t)=false::List.replicate (gap x t-1) true := by
      apply List.ext_getElem
      · rw [trace_length,List.length_cons,List.length_replicate]; omega
      intro i hi _
      rw [trace_length] at hi
      rw [trace_getElem _ _ _ hi]
      change readBit (iter F t x) i = _
      rw [reading,gap_spec live a _ (by omega)]
      cases i with
      | zero => simp
      | succ i => simp [hi]
    rw [iter_F_add] at later
    rw [← Nat.add_sub_of_le l,trace_add,first]
    rcases g with h|h
    · rw [h] at later ⊢; exact .six later
    rw [h] at later ⊢; exact .ten later

theorem startZero {x H : Nat} (p : 0<H) (ok : SurvivesTo x H) : readBit x 0=false := by
  have h := survivesTo_mono (show 1≤H by omega) ok
  change accept [x.testBit 0]=true at h
  change x.testBit 0=false
  simpa [accept,acceptRest] using h

def Batch (P : Nat → Prop) (n : Nat) := ∃ xs : List Nat,
  xs.Nodup ∧ xs.length=n ∧ ∀ x∈xs, P x

theorem collect {ws : List Word} {P : Nat → Prop} {obs : Nat → Word}
    (nd : ws.Nodup) (hit : ∀ w∈ws, ∃ x, P x ∧ obs x=w) : Batch P ws.length := by
  suffices ∃ xs : List Nat, xs.Nodup ∧ xs.map obs=ws ∧ ∀ x∈xs, P x by
    obtain ⟨xs,h,e,p⟩ := this
    exact ⟨xs,h,by rw [← e,List.length_map],p⟩
  induction ws with
  | nil => exact ⟨[],by simp,rfl,by simp⟩
  | cons w ws ih =>
    obtain ⟨x,px,e⟩ := hit w (by simp)
    obtain ⟨m,u⟩ := List.nodup_cons.mp nd
    obtain ⟨xs,h,f,p⟩ := ih u (fun v a => hit v (by simp [a]))
    refine ⟨x::xs,List.nodup_cons.mpr ⟨fun a => m ?_,h⟩,by simp [e,f],?_⟩
    · rw [← f]; exact List.mem_map.mpr ⟨x,a,e⟩
    intro y a
    rcases List.mem_cons.mp a with rfl|b
    · exact px
    exact p y b

theorem cover {P : Nat → Prop} {n d Y : Nat} (batch : Batch P n)
    (law : ∀ x, P x → SurvivesTo x (d+11) ∧ iter F d x=Y)
    (endZero : Y.testBit 0=false) :
    ∃ ts : List Word, ts.Nodup ∧ ts.length=n ∧ ts ⊆ words d ∧
      ∀ w∈ts, ∃ x, P x ∧ trace x d=w := by
  obtain ⟨xs,h,rfl,p⟩ := batch
  let f := fun x => trace x d
  have nd : (xs.map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    have aux (l : List Nat) (a : l.Nodup) (b : ∀ x∈l, P x) :
        l.Pairwise (fun x z => f x≠f z) := by
      induction l with
      | nil => simp
      | cons x l ih =>
        obtain ⟨miss,u⟩ := List.nodup_cons.mp a
        refine List.pairwise_cons.mpr ⟨?_,ih u (fun z m => b _ (by simp [m]))⟩
        intro z m eq
        have ex := (law _ (b x (by simp))).2
        have ez := (law _ (b z (by simp [m]))).2
        have same := (iter_F_and_trace_injective_on_seeds.2 d x z).mp ⟨ex.trans ez.symm,eq⟩
        exact miss (same.symm ▸ m)
    exact aux xs h p
  refine ⟨xs.map f,nd,List.length_map f,?_,?_⟩
  rotate_left
  · intro w mem
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp mem
    exact ⟨x,p x m,rfl⟩
  intro w mem
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp mem
  obtain ⟨live,eq⟩ := law _ (p x m)
  have b : readBit x d=false := by unfold readBit; rw [eq,endZero]
  have a := toBlocks (t:=0) (n:=d) (by simpa using live) (startZero (by omega) live) (by simpa using b)
  change Blocks (trace x d) at a
  have := complete a
  rwa [trace_length] at this

theorem cap {P : Nat → Prop} {n d Y : Nat} (batch : Batch P n)
    (law : ∀ x, P x → SurvivesTo x (d+11) ∧ iter F d x=Y)
    (endZero : Y.testBit 0=false) : n≤tally d := by
  obtain ⟨_,nd,rfl,sub,_⟩ := cover batch law endZero
  exact nd.length_le_of_subset sub

theorem exact_iff {P : Nat → Prop} {d Y : Nat}
    (law : ∀ x, P x → SurvivesTo x (d+11) ∧ iter F d x=Y)
    (endZero : Y.testBit 0=false) :
    Batch P (tally d) ↔ ∀ w∈words d, ∃ x, P x ∧ trace x d=w := by
  refine ⟨?_,fun hit => collect (obs:=fun x => trace x d) (unique d) hit⟩
  intro batch w mem
  obtain ⟨ts,nd,len,sub,hit⟩ := cover batch law endZero
  apply hit
  apply Classical.byContradiction
  intro absent
  have ext : w::ts ⊆ words d := by
    intro a m
    rcases List.mem_cons.mp m with rfl|h
    · exact mem
    exact sub h
  have bad := (List.nodup_cons.mpr ⟨absent,nd⟩).length_le_of_subset ext
  rw [List.length_cons,len,tally] at bad
  omega
#print axioms exact_iff
#print axioms cap
end ResetCount
