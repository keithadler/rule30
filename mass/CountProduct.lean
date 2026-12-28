import CountFloor
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint
namespace CountLift
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- Distinct final rows give disjoint sets of ancestors. -/
theorem multiply {P : Nat → Prop} {Q : Nat → Nat → Prop} {m n : Nat}
    (b : Batch P m) (each : ∀ Z, P Z → Batch (Q Z) n)
    (apart : ∀ X Y x, Q X x → Q Y x → X=Y) :
    Batch (fun x => ∃ Z, P Z ∧ Q Z x) (m*n) := by
  obtain ⟨zs,nd,rfl,all⟩ := b
  suffices aux : ∀ us : List Nat, us.Nodup → (∀ Z∈us, P Z) →
      Batch (fun x => ∃ Z∈us, P Z ∧ Q Z x) (us.length*n) by
    obtain ⟨xs,h,l,a⟩ := aux zs nd all
    refine ⟨xs,h,l,?_⟩
    intro x hx
    obtain ⟨Z,_,p,q⟩ := a x hx
    exact ⟨Z,p,q⟩
  intro us
  induction us with
  | nil => intro _ _;exact ⟨[],by simp,by simp,by simp⟩
  | cons Z us ih =>
    intro d ok
    obtain ⟨no,rest⟩ := List.nodup_cons.mp d
    have p := ok Z (by simp)
    obtain ⟨a,u,l,r⟩ := each Z p
    obtain ⟨b,v,k,s⟩ := ih rest (fun X h => ok X (by simp [h]))
    refine ⟨a++b,List.nodup_append.mpr ⟨u,v,?_⟩,?_,?_⟩
    · intro x hx y hy eq
      subst y
      obtain ⟨Y,mem,_,q⟩ := s x hy
      exact no ((apart _ _ _ (r x hx) q).symm ▸ mem)
    · rw [List.length_append,List.length_cons,Nat.succ_mul,l,k,Nat.add_comm]
    intro x h
    rcases List.mem_append.mp h with e|e
    · exact ⟨Z,by simp,p,r _ e⟩
    obtain ⟨Y,m,g,q⟩ := s x e
    exact ⟨Y,by simp [m],g,q⟩

theorem actual_rows {b : Nat} (tip : b∈tips) (r : Nat) :
    ∃ h∈reps, Batch (fun x => x.log2=r+5077 ∧ x >>> (r+4978)=h ∧
      SurvivesTo x (r+522)) (tally (2*((r+50)/2))*tally 472) := by
  obtain ⟨h,head,c,_,batch⟩ := abundance_finite tip r
  obtain ⟨xs,nd,len,ok⟩ := multiply (Q:=fun Z => Row (r+5077) h 472 Z (r+50))
    (n:=tally 472) batch (fun _ p => p.2.2.1)
    (fun _ _ _ a b => a.2.2.1.symm.trans b.2.2.1)
  refine ⟨h,head,xs,nd,len,?_⟩
  intro x mem
  obtain ⟨_,_,sz,p,_,s⟩ := ok x mem
  exact ⟨sz,p,by rwa [show r+522=472+(r+50) by omega]⟩

theorem floor {i H : Nat} (wide : 5077≤i)
    (no : Deficit i H) : i<H+5027 := by
  apply Nat.lt_of_not_ge
  intro bad
  let r := i-5077
  have tip : ChainBand.band[6]!∈tips := List.mem_cons.mpr (.inl rfl)
  obtain ⟨h,head,c,_,zs,_,len,all⟩ := abundance_finite tip r
  obtain ⟨v,hw,l,_⟩ := fill_even (n:=2*((r+50)/2)) (by omega) (by omega)
  have mem := complete hw
  rw [l] at mem
  have pos := List.length_pos_of_mem mem
  change 0<tally (2*((r+50)/2)) at pos
  obtain ⟨Z,m⟩ := List.exists_mem_of_length_pos (show 0<zs.length by omega)
  obtain ⟨_,z,a,g⟩ := all Z m
  rw [show i=r+5077 by unfold r;omega] at no
  apply no 140 (by decide) (by decide) (by decide) h head Z z
  have le : H≤r+50 := by unfold r;omega
  obtain ⟨xs,nd,eq,p⟩ := a
  obtain ⟨ys,d,e,q⟩ := g
  refine ⟨⟨xs,nd,eq,?_⟩,ys,d,e,?_⟩
  · intro x hx
    obtain ⟨w,u,t,s⟩ := p x hx
    exact ⟨w,u,t,survivesTo_mono (by omega) s⟩
  intro Y hy
  obtain ⟨u,t,vs,vn,vl,b⟩ := q Y hy
  refine ⟨u,survivesTo_mono (by omega) t,vs,vn,vl,?_⟩
  intro x hx
  obtain ⟨w,k,o,s⟩ := b x hx
  exact ⟨w,k,o,survivesTo_mono (by omega) s⟩
#print axioms actual_rows
#print axioms floor
end CountLift
