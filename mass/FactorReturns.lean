import FactorGrowth
open GapBalance
namespace FactorGrowth
set_option maxHeartbeats 4000000

def Limited (f : Nat → Nat) (K : Nat) :=
  ∀ i j n, i<j → EqAt f i j n → n≤j+K

variable {f : Nat → Nat} {R N K D n L : Nat}

/-- Extend a repeated factor up to the first unequal symbols and keep
the last L symbols. Both occurrences end near position 2n when the
later start is at most n+D. -/
theorem locate (lim : Limited f K) (room : 2*n+2*D+K≤R)
    (lack : ¬Rich f R n (n+D+1)) (le : L≤n) :
    ∃ u, 2*n≤u+L+K ∧ u+L≤2*n+2*D+K ∧ Split f R u L := by
  obtain ⟨i,j,lt,hj,eq⟩ := collision lack (by omega)
  have jl := lim i j n lt eq
  have find (a : Nat) (l : n≤a) (e : EqAt f i j a) :
      ∃ m, n≤m ∧ m≤j+K ∧ EqAt f i j m ∧ f (i+m)≠f (j+m) := by
    generalize hd : j+K-a=d
    induction d generalizing a with
    | zero =>
      refine ⟨a,l,lim i j a lt e,e,?_⟩
      intro same
      have r := lim i j (a+1) lt (by
        intro k hk
        by_cases u : k=a
        · subst k;exact same
        exact e k (by omega))
      omega
    | succ d ih =>
      by_cases s : f (i+a)=f (j+a)
      · apply ih (a+1) (by omega) _ (by omega)
        intro k hk
        by_cases u : k=a
        · subst k;exact s
        exact e k (by omega)
      exact ⟨a,l,lim i j a lt e,e,s⟩
  obtain ⟨m,l,h,s,diff⟩ := find n (by omega) eq
  let u := j+m-L
  let v := i+m-L
  have a : u+L=j+m := by unfold u;omega
  have c : v+L=i+m := by unfold v;omega
  refine ⟨u,by omega,by omega,by omega,v,by omega,?_,by rw [a,c];exact Ne.symm diff⟩
  intro k hk
  rw [show u+k=j+(m-L+k) by omega,show v+k=i+(m-L+k) by omega]
  exact (s _ (by omega)).symm

theorem down (lim : Limited f K) (room : 2*N+2*D+K≤R)
    (lack : ¬Rich f R N (N+D+1)) (le : n≤N) : ¬Rich f R n (n+D+1) := by
  generalize hd : N-n=d
  induction d generalizing n with
  | zero => rwa [show n=N by omega]
  | succ d ih =>
    have next := ih (n:=n+1) (by omega) (by omega)
    obtain ⟨i,_,_,s⟩ := locate lim (by omega) next (by omega : n≤n+1)
    intro h
    exact next (by rw [show n+1+D+1=n+D+1+1 by omega];exact grow h s)

theorem dense (lim : Limited f K) (room : 2*N+2*D+K≤R)
    (lack : ¬Rich f R N (N+D+1)) {u : Nat}
    (lo : 2*L≤u+L+K+2) (hi : u+L+K<2*N) :
    ∃ v, u<v ∧ v≤u+(2*D+2*K+2) ∧ Split f R v L := by
  let n := (u+L+K)/2+1
  have ne : L≤n ∧ n≤N := by unfold n;omega
  obtain ⟨v,a,b,s⟩ := locate lim (by omega) (down lim room lack ne.2) ne.1
  exact ⟨v,by unfold n at *;omega,by unfold n at *;omega,s⟩

theorem two (lim : Limited f K) (room : 2*N+2*D+K≤R)
    (lack : ¬Rich f R N (N+D+1))
    (lo : 4*D+4*K+4≤L) (hi : L+4*D+4*K+4≤N) : Double f R L := by
  apply Classical.byContradiction
  intro single
  have same {u v} (x : Split f R u L) (y : Split f R v L) : EqAt f u v L :=
    Classical.byContradiction (fun ne => single ⟨u,v,x,y,ne⟩)
  obtain ⟨a,al,ah,x⟩ := locate lim (by omega) (down (n:=L) lim room lack (by omega)) (Nat.le_refl L)
  obtain ⟨c,cl,ch,y⟩ := dense (L:=L) (u:=a) lim room lack (by omega) (by omega)
  let d := c-a
  have ds : 0<d ∧ d≤2*D+2*K+2 ∧ a+d=c := by unfold d;omega
  have run (k : Nat) : ∃ u, a≤u ∧ (a+k≤u ∨ 2*c+K<u+L) ∧ Split f R u L ∧
      ∀ i, a≤i → i+d<u+L → f i=f (i+d) := by
    induction k with
    | zero =>
      refine ⟨a,by omega,by omega,x,?_⟩
      intro i l h
      have e := same x y (i-a) (by omega)
      rwa [show a+(i-a)=i by omega,show c+(i-a)=i+d by omega] at e
    | succ k ih =>
      obtain ⟨u,l,h,p,old⟩ := ih
      by_cases done : 2*c+K<u+L
      · exact ⟨u,l,.inr done,p,old⟩
      obtain ⟨v,r,s,q⟩ := dense (L:=L) (u:=u) lim room lack (by omega) (by omega)
      exact ⟨v,by omega,by omega,q,stretch l r (by omega) (same p q) old⟩
  obtain ⟨u,l,h,_,period⟩ := run (2*c+K+1)
  have bad := lim a c (c+K+1) cl (by
    intro i hi
    rw [show c+i=a+i+d by omega]
    exact period _ (by omega) (by omega))
  omega
end FactorGrowth
