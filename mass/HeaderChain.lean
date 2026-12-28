import HeaderSpatial
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier ResetCount Adjacent Frame80 Endpoint Repeat84 MixedClock
namespace CountLift.Header.Spatial
set_option maxHeartbeats 3000000

/-- endAt bounds the closing reset of the nth ten after reset t. -/
def endAt (r t : Nat) : Nat → Nat
  | 0 => t
  | n+1 => r+64+2*endAt r t n

theorem formula (r t n : Nat) : endAt r t n + (r+64) = 2^n*(t+(r+64)) := by
  induction n with
  | zero => simp [endAt]
  | succ n ih =>
    rw [endAt,Nat.pow_succ',Nat.mul_assoc,← ih]
    omega

/-- The chain records the next ten, not an arbitrary subsequence of tens. -/
def Chain (Y t : Nat) : Nat → Nat → Prop
  | 0, v => v=t
  | n+1, v => ∃ a u, Chain Y t n a ∧ Step Y a u ∧ v=u+10

theorem uniform {r c Y t n : Nat} (mem : c∈MarkerBand.band)
    (top : Y >>> (r+50)=iterR 50 c) (z : readBit Y t=false)
    (s : SurvivesTo Y (endAt r t n+1)) :
    ∃ v, Chain Y t n v ∧ v≤endAt r t n ∧ readBit Y v=false := by
  induction n with
  | zero => exact ⟨t,rfl,Nat.le_refl _,z⟩
  | succ n ih =>
    rw [endAt] at s ⊢
    obtain ⟨a,prev,l,zero⟩ := ih (survivesTo_mono (by omega) s)
    obtain ⟨u,h,b⟩ := step mem top zero (survivesTo_mono (by omega) s)
    exact ⟨u+10,⟨a,u,prev,h,rfl⟩,by omega,h.2.1.2.2⟩

theorem uniqueStep {Y a u v : Nat} (p : Step Y a u) (q : Step Y a v) : u=v := by
  suffices h : ∀ i j, Step Y a i → Step Y a j → i<j → False by
    have hu : ¬u<v := h u v p q
    have hv : ¬v<u := h v u q p
    omega
  rintro i j ⟨l,⟨z,g,_⟩,_⟩ ⟨_,_,_,pre⟩ lt
  have x := pre (i-a) (by omega)
  rw [Nat.add_sub_of_le l,z] at x
  have m : (i-a)%6=0 := by
    apply Classical.byContradiction
    intro ne
    simp [clock,ne] at x
  have y := pre (i-a+6) (by omega)
  rw [← Nat.add_assoc,Nat.add_sub_of_le l,show clock (i-a+6)=false by simp [clock,m]] at y
  simp [gap,y] at g

theorem unique {Y t n a b : Nat} (p : Chain Y t n a) (q : Chain Y t n b) : a=b := by
  induction n generalizing a b with
  | zero => simp [Chain] at p q; omega
  | succ n ih =>
    obtain ⟨x,u,h,s,rfl⟩ := p
    obtain ⟨y,v,k,z,rfl⟩ := q
    rw [ih h k] at s
    rw [uniqueStep s z]

theorem count {Y t n v : Nat} (h : Chain Y t n v) :
    t+10*n≤v ∧ n≤(Events Y t (v+1)).length := by
  induction n generalizing v with
  | zero => simp [Chain] at h;omega
  | succ n ih =>
    obtain ⟨a,u,p,⟨l,⟨z,g,e⟩,_⟩,rfl⟩ := h
    obtain ⟨low,prev⟩ := ih p
    let d := a+1-10
    let f := fun i => decide (t≤i ∧ readBit Y i=false ∧ gap Y i=10 ∧ readBit Y (i+10)=false)
    let w := ((List.range (u+1-d)).map (d + ·)).filter f
    have mem : u∈w := by
      refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨u-d,List.mem_range.mpr ?_,?_⟩,
        decide_eq_true ⟨by omega,z,g,e⟩⟩ <;> unfold d <;> omega
    have pos := List.length_pos_of_mem mem
    have eq : Events Y t (u+10+1)=Events Y t (a+1)++w := by
      unfold Events
      rw [show u+10+1-10=d+(u+1-d) by unfold d;omega,List.range_add,List.filter_append]
    rw [eq,List.length_append]
    omega

theorem deadlines {r c Y t n : Nat} (mem : c∈MarkerBand.band)
    (top : Y >>> (r+50)=iterR 50 c) (z : readBit Y t=false)
    (s : SurvivesTo Y (endAt r t n+1)) : n≤(Events Y t (endAt r t n+1)).length := by
  obtain ⟨v,h,l,_⟩ := uniform mem top z s
  have p := (count h).2
  generalize endAt r t n=H at *
  unfold Events at p ⊢
  rw [show H+1-10=(v+1-10)+(H+1-10-(v+1-10)) by omega,List.range_add,List.filter_append,List.length_append]
  omega

#print axioms uniform
#print axioms unique
#print axioms deadlines
end CountLift.Header.Spatial
