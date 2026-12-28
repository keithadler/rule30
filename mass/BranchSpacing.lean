import BalancedFactors
namespace GapBalance
set_option maxHeartbeats 5000000

/-- A repeat at i < j cannot have length greater than j + K − 2. -/
def Short (f : Nat → Nat) (B K : Nat) :=
  ∀ i j n, i<j → j+n≤B → EqAt f i j n → n+2≤j+K

variable {f : Nat → Nat} {K : Nat}

theorem locate (pos : 0<K) (bits : ∀ i, f i≤1) (b : Balanced f (42*K))
    (short : Short f (42*K) K) {n : Nat} (lo : 12*K≤n) (hi : n≤20*K) :
    ∃ u, 2*n≤u+13*K ∧ u+11*K≤2*n ∧ Branch f (42*K) u (12*K) := by
  obtain ⟨i,j,lt,le,eq⟩ := collision (n:=n) b (by omega)
  have jl := short i j n lt (by omega) eq
  have find (a : Nat) (l : n≤a) (e : EqAt f i j a) (h : a+2≤j+K) :
      ∃ m, n≤m ∧ m+2≤j+K ∧ EqAt f i j m ∧ f (i+m)≠f (j+m) := by
    generalize hd : j+K-(a+2)=d
    induction d generalizing a with
    | zero =>
      refine ⟨a,l,h,e,?_⟩
      intro same
      have r := short i j (a+1) lt (by omega) (by
        intro k hk
        by_cases u : k=a
        · subst k;exact same
        exact e k (by omega))
      omega
    | succ d ih =>
      by_cases s : f (i+a)=f (j+a)
      · apply ih (a+1) (by omega) _ (by omega) (by omega)
        intro k hk
        by_cases u : k=a
        · subst k;exact s
        exact e k (by omega)
      exact ⟨a,l,h,e,s⟩
  obtain ⟨m,l,h,s,diff⟩ := find n (by omega) eq jl
  let u := j+m-12*K
  let v := i+m-12*K
  have a : u+12*K=j+m := by unfold u;omega
  have c : v+12*K=i+m := by unfold v;omega
  refine ⟨u,by omega,by omega,by omega,?_⟩
  intro x hx
  by_cases t : f (j+m)=x
  · exact ⟨u,by omega,fun _ _ => rfl,by rw [a,t]⟩
  refine ⟨v,by omega,?_,by rw [c]; have := bits (i+m);have := bits (j+m);omega⟩
  intro k hk
  rw [show u+k=j+(m-12*K+k) by omega,show v+k=i+(m-12*K+k) by omega]
  exact (s _ (by omega)).symm

/-- A new copy overlapping by at least d preserves the old period d. -/
theorem stretch {a u v d N : Nat} (lo : a≤u) (step : u<v) (overlap : v+d≤u+N)
    (same : EqAt f u v N)
    (old : ∀ i, a≤i → i+d<u+N → f i=f (i+d)) :
    ∀ i, a≤i → i+d<v+N → f i=f (i+d) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro l h
    by_cases e : i+d<u+N
    · exact old i l e
    have p := ih (u+(i-v)) (by omega) (by omega) (by omega)
    have x := same (i-v) (by omega)
    have y := same (i-v+d) (by omega)
    rw [show v+(i-v)=i by omega] at x
    rw [← Nat.add_assoc,← Nat.add_assoc v,show v+(i-v)=i by omega] at y
    exact x.symm.trans (p.trans y)

theorem incompatible (pos : 0<K) (bits : ∀ i, f i≤1) (b : Balanced f (42*K))
    (short : Short f (42*K) K) : False := by
  have get (k : Nat) (hk : k≤4) :
      ∃ u, 11*K+4*k*K≤u ∧ u≤13*K+4*k*K ∧ Branch f (42*K) u (12*K) := by
    have l := Nat.mul_le_mul_right K hk
    obtain ⟨u,x,y,p⟩ := locate (n:=12*K+2*(k*K)) pos bits b short (by omega) (by omega)
    simp only [Nat.mul_assoc]
    exact ⟨u,by omega,by omega,p⟩
  obtain ⟨a,al,ah,x⟩ := get 0 (by decide)
  obtain ⟨c,cl,ch,y⟩ := get 1 (by decide)
  simp only [Nat.mul_zero,Nat.zero_mul,Nat.add_zero,Nat.mul_one] at al ah cl ch
  let d := c-a
  have ds : 0<d ∧ d≤6*K ∧ a+d=c := by unfold d;omega
  have chain (k : Nat) (hk : k≤4) :
      ∃ u, 11*K+4*k*K≤u ∧ u≤13*K+4*k*K ∧ Branch f (42*K) u (12*K) ∧ a≤u ∧
      ∀ i, a≤i → i+d<u+12*K → f i=f (i+d) := by
    induction k with
    | zero =>
      simp only [Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
      refine ⟨a,al,ah,x,Nat.le_refl _,?_⟩
      intro i l h
      have s := unique b x y (i-a) (by omega)
      rwa [show a+(i-a)=i by omega,show c+(i-a)=i+d by omega] at s
    | succ k ih =>
      obtain ⟨u,l,h,p,au,old⟩ := ih (by omega)
      obtain ⟨v,r,s,q⟩ := get (k+1) hk
      refine ⟨v,r,s,q,?_,?_⟩
      · rw [Nat.mul_succ,Nat.add_mul] at r;omega
      rw [Nat.mul_succ,Nat.add_mul] at r s
      exact stretch (by omega) (by omega) (by omega) (unique b p q) old
  obtain ⟨u,l,h,_,_,run⟩ := chain 4 (by decide)
  simp only [show 4*4=(16:Nat) by decide] at l h
  have bad := short a c (19*K) (by omega) (by omega) (by
    intro i hi
    rw [show c+i=a+i+d by omega]
    exact run _ (by omega) (by omega))
  omega
end GapBalance
