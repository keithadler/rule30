import AbstractGaps
open GapBalance FactorGrowth
namespace AbstractGaps
set_option maxHeartbeats 6000000

theorem block (n : Nat) : count word (20*n) 20=8+8*payload n := by
  have bit (i : Nat) (l : i<20) : word (20*n+i) =
      if i<3 then 0 else if i=5 then (tm n).toNat else if i=6 then (!tm n).toNat
      else if 8≤i ∧ i%3≠1 then payload n else 1 := by
    simp only [word,show (20*n+i)%20=i by omega,show (20*n+i)/20=n by omega]
  simp only [count,bit _ (by decide : 0<20)]
  simp (disch:=decide) only [bit]
  cases e : tm n <;> simp <;> omega

theorem blocks (a n : Nat) : count word (20*a) (20*n)=8*n+8*count payload a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,GapBalance.add,← Nat.mul_add,block,ih,count];omega

theorem levels (k : Nat) : count payload (4^k) (4^k)=0 ∧
    count payload (2*4^k) (2*4^k)=2*4^k := by
  have e : 4^k=2^(2*k) := by rw [Nat.pow_mul]
  have band (a r : Nat) (eq : a=2^r) (n : Nat) (l : n≤a) :
      count payload a n=if r%2=1 then n else 0 := by
    induction n with
    | zero => simp [count]
    | succ n ih =>
      have pos : 0<a := eq.symm ▸ Nat.pow_pos (by decide)
      have hi : (a+n).log2=r := by
        rw [Nat.log2_eq_iff (by omega),Nat.pow_succ,← eq];omega
      rw [count,ih (by omega),payload,hi]
      split <;> split <;> omega
  have u := band _ _ e (4^k) (by omega)
  have v := band (2*4^k) (2*k+1) (by rw [Nat.pow_succ,← e,Nat.mul_comm]) (2*4^k) (by omega)
  rw [ite_eq_right (by omega : ¬(2*k)%2=1)] at u
  rw [ite_eq_left (by omega : (2*k+1)%2=1)] at v
  exact ⟨u,v⟩

theorem many (k : Nat) : 2*4^k≤3*count payload 0 (4^k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have a := GapBalance.add payload 0 (4^k) (4^k)
    have b := GapBalance.add payload 0 (2*4^k) (2*4^k)
    rw [Nat.zero_add,← Nat.two_mul,(levels k).1] at a
    rw [Nat.zero_add,(levels k).2] at b
    rw [Nat.pow_succ,show 4^k*4=2*4^k+2*4^k by omega,b,a]
    omega

theorem choose_scale (a : Nat) : ∃ k : Nat, a<20*4^k ∧ 20*4^k≤4*a+20 := by
  induction a with
  | zero => exact ⟨0,by decide,by decide⟩
  | succ a ih =>
    obtain ⟨k,h,u⟩ := ih
    by_cases e : a+1<20*4^k
    · exact ⟨k,e,by omega⟩
    exact ⟨k+1,by rw [Nat.pow_succ];omega,by rw [Nat.pow_succ];omega⟩

theorem swing_shift (t s : Nat) (l : 4≤s) (small : 2*t≤s) :
    Swing (fun i => word (t+i)) s := by
  obtain ⟨k,a,h⟩ := choose_scale (235*s)
  let j := 20*4^k
  have x : count word 0 j=8*4^k+8*count payload 0 (4^k) := blocks 0 _
  have y : count word j j=8*4^k := by unfold j;rw [blocks,(levels k).1];simp
  let f := fun i => word (t+i)
  have shift (i n : Nat) : count f i n=count word (t+i) n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [count,count,ih,Nat.add_assoc]
  have move (i : Nat) : count word i j ≤ count f i j+t ∧ count f i j≤count word i j+t := by
    have u := GapBalance.add word i j t
    have v := GapBalance.add word i t j
    rw [Nat.add_comm j t] at u
    rw [shift,Nat.add_comm t i]
    have := counts_le binary i t
    have := counts_le binary (i+j) t
    omega
  have d := GapBalance.add f 0 j j
  rw [Nat.zero_add,← Nat.two_mul] at d
  have := many k
  have := move 0
  have := move j
  change Swing f s
  refine ⟨j,?_,?_,?_,?_⟩ <;> unfold j at * <;> omega

theorem swing_all (s : Nat) (l : 4≤s) : Swing word s := by
  simpa using swing_shift 0 s l (by omega)

theorem pairs (t : Nat) : Pair (fun i => word (t+i)) 25 := by
  let a := 20*((t+19)/20)-t
  have l : a<20 := by unfold a;omega
  have e : (t+a)%20=0 := by unfold a;omega
  refine ⟨a+3,a,0,by omega,by omega,.inr (by omega),?_,?_,?_,?_,by intro i h;omega,by intro i h;omega⟩
  · simp [word,show (t+(a+3))%20=3 by omega]
  · simp [word,show (t+(a+3+0+1))%20=4 by omega]
  · exact zero _ (by omega)
  · exact zero _ (by omega)

/-- The interior can even be required to be a single six. -/
theorem nonempty (t : Nat) : ∃ a b, a+3≤b ∧ b+3≤27 ∧
    word (t+a)=0 ∧ word (t+(a+1))=0 ∧ word (t+(a+2))=0 ∧
    word (t+b)=1 ∧ word (t+(b+1))=0 ∧ word (t+(b+2))=1 := by
  let n := (t+19)/20
  let a := 20*n-t
  have l : a<20 ∧ t+a=20*n := by unfold a n;omega
  have x (i : Nat) (h : i<8) : word (t+(a+i))=
      if i<3 then 0 else if i=5 then (tm n).toNat else if i=6 then (!tm n).toNat else 1 := by
    simp only [word,show (t+(a+i))%20=i by omega,show (t+(a+i))/20=n by omega]
    simp [show ¬8≤i by omega]
  have pre : word (t+a)=0 ∧ word (t+(a+1))=0 ∧ word (t+(a+2))=0 :=
    ⟨zero _ (by omega),zero _ (by omega),zero _ (by omega)⟩
  cases e : tm n
  · refine ⟨a,a+4,by omega,by omega,pre.1,pre.2.1,pre.2.2,?_⟩
    rw [Nat.add_assoc a 4 1,Nat.add_assoc a 4 2,x 4 (by decide),x 5 (by decide),x 6 (by decide),e]
    decide
  · refine ⟨a,a+5,by omega,by omega,pre.1,pre.2.1,pre.2.2,?_⟩
    rw [Nat.add_assoc a 5 1,Nat.add_assoc a 5 2,x 5 (by decide),x 6 (by decide),x 7 (by decide),e]
    decide

#print axioms swing_shift
#print axioms nonempty
theorem coexist :
    (∀ i, word i≤1) ∧ (∀ t, Pair (fun i => word (t+i)) 25) ∧
    (∀ t s, 4≤s → Rich (fun i => word (t+i)) (1301*s) (600*s) (651*s-50)) ∧
    ∀ s, 4≤s → Swing word s :=
  ⟨binary,pairs,dense,swing_all⟩
#print axioms coexist
end AbstractGaps
