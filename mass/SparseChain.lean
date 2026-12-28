import MixedFrontier
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Adjacent Frame80
namespace MixedClock

/-- If a,a is forbidden, consume a and its forced successor as one block.
Use a = 0 to allow both doubles. -/
def cost (a g : Nat) := if g=a then 16 else g

private theorem pos6 (a : Nat) : 0 < cost a 6 := by unfold cost; split <;> omega
private theorem pos10 (a : Nat) : 0 < cost a 10 := by unfold cost; split <;> omega

def countBlocks (a n : Nat) : Nat :=
  if n=0 then 1 else countBlocks a (n-cost a 6) + countBlocks a (n-cost a 10)
termination_by n
decreasing_by all_goals have := pos6 a; have := pos10 a; omega

def indexBlocks (a y t n : Nat) : Nat :=
  if n=0 then 0 else if gap y t=6 then
    indexBlocks a y (t+cost a 6) (n-cost a 6)
  else countBlocks a (n-cost a 6) + indexBlocks a y (t+cost a 10) (n-cost a 10)
termination_by n
decreasing_by all_goals have := pos6 a; have := pos10 a; omega

theorem index_bound (a y t n : Nat) : indexBlocks a y t n < countBlocks a n := by
  induction n using Nat.strongRecOn generalizing t with
  | ind n ih =>
    rw [countBlocks,indexBlocks]
    split
    · decide
    have u := pos6 a
    have v := pos10 a
    have l := ih (n-cost a 6) (by omega) (t+cost a 6)
    have r := ih (n-cost a 10) (by omega) (t+cost a 10)
    split <;> omega

def After (y a s : Nat) := ∀ t, s≤t → readBit y t=false → ¬Double y a t

private theorem block {a y s t : Nat} (live : Immortal y) (no : After y a s)
    (late : s≤t) (z : readBit y t=false) :
    readBit y (t+cost a (gap y t))=false ∧
    ∀ i, i<cost a (gap y t) → readBit y (t+i)=cycle (gap y t) i := by
  have r := reset (live _) z
  by_cases e : gap y t=a
  · have diff : gap y (t+gap y t) ≠ a := fun h => no t late z ⟨e,h⟩
    have u := sizeGap y t
    have v := sizeGap y (t+gap y t)
    rw [cost,ite_eq_left e]
    constructor
    · have h := reset (live _) r
      rw [show t+gap y t+gap y (t+gap y t)=t+16 by omega] at h
      exact h
    intro i hi
    by_cases lo : i≤gap y t
    · rw [gap_spec (live _) z _ lo,cycle]; congr 1; exact propext (by omega)
    rw [show t+i=t+gap y t+(i-gap y t) by omega,
        gap_spec (live _) r _ (by omega),cycle]
    congr 1
    exact propext (by omega)
  rw [cost,ite_eq_right e]
  refine ⟨r,?_⟩
  intro i hi
  rw [gap_spec (live _) z _ (by omega),cycle]
  congr 1
  exact propext (by omega)

theorem same_word {a y s t u n : Nat} (live : Immortal y) (no : After y a s)
    (l : s≤t) (r : s≤u) (zt : readBit y t=false) (zu : readBit y u=false)
    (eq : indexBlocks a y t n=indexBlocks a y u n) :
    ∀ i, i<n+6 → readBit y (t+i)=readBit y (u+i) := by
  induction n using Nat.strongRecOn generalizing t u with
  | ind n ih =>
    intro i hi
    have f := sizeGap y t
    have g := sizeGap y u
    by_cases empty : n=0
    · rw [gap_spec (live _) zt i (by omega),gap_spec (live _) zu i (by omega),
        decide_eq_decide]
      omega
    conv at eq => rhs; rw [indexBlocks]
    rw [indexBlocks,ite_eq_right (by omega : n≠0),ite_eq_right (by omega : n≠0)] at eq
    have less (j : Nat) := index_bound a y (j+cost a 6) (n-cost a 6)
    have matchGap : gap y t=gap y u := by
      have := less t
      have := less u
      split at eq <;> split at eq <;> omega
    have next : indexBlocks a y (t+cost a (gap y t)) (n-cost a (gap y t)) =
        indexBlocks a y (u+cost a (gap y t)) (n-cost a (gap y t)) := by
      rw [← matchGap] at eq
      rcases f with e|e <;> simpa [e] using eq
    obtain ⟨p,h⟩ := block live no l zt
    obtain ⟨q,k⟩ := block live no r zu
    rw [← matchGap] at q k
    let d := cost a (gap y t)
    by_cases small : i<d
    · exact (h i small).trans (k i small).symm
    have pos : 0<d := by unfold d; rcases f with e|e <;> rw [e]; exact pos6 a; exact pos10 a
    have b := ih (n-d) (by omega) (t:=t+d) (u:=u+d) (by omega) (by omega) p q next (i-d) (by omega)
    rwa [show t+d+(i-d)=t+i by omega,show u+d+(i-d)=u+i by omega] at b

theorem close {y a s : Nat} (live : Immortal y) (no : After y a s) (n : Nat) :
    ∃ t u L, s≤t ∧ t<u ∧ u-t≤40*countBlocks a n ∧ u≤s+9+40*countBlocks a n ∧ u%8=t%8 ∧
      readBit y t=false ∧ readBit y u=false ∧ n+6≤L ∧ u+L≤y.log2+2*u+6 ∧
      (∀ i, i<L → readBit y (t+i)=readBit y (u+i)) ∧ readBit y (t+L)≠readBit y (u+L) := by
  let N := 4*countBlocks a n
  obtain ⟨v,l,h,z⟩ := nearby s (live _)
  let f (j : Nat) := 4*indexBlocks a y (atGap y v j) n + (atGap y v j)%8/2
  have small (j : Nat) (_ : j≤N) : f j<N := by
    have := index_bound a y (atGap y v j) n
    unfold f N; omega
  obtain ⟨i,j,lt,le,eq⟩ := collide N f small
  let t := atGap y v i
  let u := atGap y v j
  change 4*indexBlocks a y t n+t%8/2=4*indexBlocks a y u n+u%8/2 at eq
  have lo : s≤t := by have := span y v i; unfold t; omega
  have tu : t<u := by
    have g := (span y t (j-i)).1
    unfold t at *
    rw [← joinGap,show i+(j-i)=j by omega] at g
    unfold u; omega
  have hi : u≤s+9+40*countBlocks a n := by
    have := span y v j
    unfold u; unfold N at le; omega
  have sep : u-t≤40*countBlocks a n := by
    have := span y v i
    have := span y v j
    unfold t u; unfold N at le; omega
  have rt : readBit y t=false := zeroAt z i (live _)
  have ru : readBit y u=false := zeroAt z j (live _)
  have et := (atReset live rt).1
  have eu := (atReset live ru).1
  have same := same_word (n:=n) live no lo (by omega) rt ru (by omega)
  obtain ⟨m,c,cap,ne⟩ := splitGap (nonzero live) tu rt ru (live _)
  let L := atGap y t m-t+6
  have off := offset c
  have st := span y t m
  have diff : readBit y (t+L)≠readBit y (u+L) := by
    rw [show t+L=atGap y t m+6 by unfold L; omega,show u+L=atGap y u m+6 by unfold L; omega]
    intro sameBit
    apply ne
    unfold gap
    rw [sameBit]
  exact ⟨t,u,L,lo,tu,sep,hi,by omega,rt,ru,Nat.le_of_not_gt (fun e => diff (same L e)),
    by unfold L; omega,agreement live rt ru c,diff⟩

def radius (a N : Nat) := 40 * countBlocks a (8*N+3)

theorem tight {k h y a s : Nat} (wide : 257≤k) (head : h∈reps)
    (row : PhaseStep.Row k h y) (live : Immortal y) (no : After y a s)
    (N : Nat) (late : 5163≤s) (large : k≤s) :
    ∃ t i j q, s≤t ∧ s≤i ∧ i<j ∧ j+8*N≤4*s+2*radius a N ∧ i%8=j%8 ∧
      j-i≤radius a N ∧ 100≤q ∧ q≤106 ∧ q%2=0 ∧
      ∀ u, u≤N → ∀ v∈Odd80.codes, Sourced y t (i+8*u) (j+8*u) h (q+8*(N-u)) v := by
  obtain ⟨t,u,L,l,lt,sep,hi,ph,rt,ru,len,cap,same,ne⟩ := close live no (8*N+3)
  have even := (atReset live rt).1
  let d := 90+(t-90)%8
  have lo : 90≤d := by unfold d; omega
  have up : d≤96 := by unfold d; omega
  have align : t%8=d%8 := by unfold d; omega
  have c := sourced_slide wide head row live (by omega) lt ph rt ru same ne align lo up
  let r := d+L
  have low : 99+8*N≤r := by unfold r; omega
  obtain ⟨x,z,fx,fz,split,_⟩ := c 0 (by unfold r at low; omega) code (by decide +kernel)
  have er : r%2=0 := by simpa [r] using split_even fx.2.2.2.2 fz.2.2.2.2 split
  let m := (r-99-8*N)/8
  let q := r-8*m-8*N
  rw [row.2.2.1] at cap
  refine ⟨t,k+t-d+8*m,k+u-d+8*m,q,l,by omega,by omega,?_,by omega,?_,
    by unfold q m; omega,by unfold q m; omega,by unfold q; omega,?_⟩
  · unfold radius m r; omega
  · unfold radius; omega
  intro j bound v hv
  have f := c (m+j) (by unfold m r; omega) v hv
  rwa [show k+t-d+8*(m+j)=k+t-d+8*m+8*j by omega,
    show k+u-d+8*(m+j)=k+u-d+8*m+8*j by omega,
    show d+L-8*(m+j)=q+8*(N-j) by unfold q m r; omega] at f
#print axioms tight

theorem after_tail {y s a t x : Nat} (no : After y a s) (l : s≤t)
    (src : FromTail y t x) : After x a 98 := by
  obtain ⟨d,j,h,e,m⟩ := src
  intro i hi r p
  have g := (shift_double x d a (i-d)).mpr (by rw [Nat.add_sub_of_le (by omega)]; exact p)
  have z : readBit (iter F d x) (i-d)=false := by
    rw [reading,Nat.add_sub_of_le (by omega)]; exact r
  rw [m] at g z
  rw [reading] at z
  exact no _ (by omega) z ((shift_double _ _ _ _).mp g)

def Block (a s N H h : Nat) := ∀ i j q,
    s≤i → i<j → j+8*N≤4*s+2*radius a N → i%8=j%8 → j-i≤radius a N →
    100≤q → q≤106 → q%2=0 →
    ∃ u, u≤N ∧ ∃ v∈Odd80.codes, ∀ x z,
      FrameTo (i+8*u) h v x H → FrameTo (j+8*u) h v z H →
      ¬Reject x a H → ¬Reject z a H → ¬SplitAt x z (q+8*(N-u))

def Breaks (a : Nat) := ∀ h∈reps, ∀ M, ∃ s N H, M≤s ∧ Block a s N H h

private theorem not_rejected {y s a t x : Nat} (no : After y a s) (l : s≤t)
    (src : FromTail y t x) (live : Immortal x) (H : Nat) : ¬Reject x a H := by
  rintro (bad|⟨j,hi,_,z,w⟩)
  · exact bad (live _)
  exact after_tail no l src j hi z w

theorem break_forces {a k h y : Nat} (test : Breaks a) (wide : 257≤k) (head : h∈reps)
    (row : PhaseStep.Row k h y) (live : Immortal y) : Often y (Double y a) := by
  intro S
  apply Classical.byContradiction
  intro bad
  obtain ⟨s,N,H,lo,b⟩ := test h head (S+k+5163)
  have no : After y a s := fun j l z w => bad ⟨j,by omega,z,w⟩
  obtain ⟨t,i,j,q,l,r,e,f,g,h₁,h₂,h₃,h₄,pairs⟩ :=
    tight wide head row live no N (by omega) (by omega)
  obtain ⟨u,bound,v,mem,ban⟩ := b i j q r e f g h₁ h₂ h₃ h₄
  obtain ⟨x,z,⟨nx,lx,hx,vx,sx⟩,⟨nz,lz,hz,vz,sz⟩,diff,px,pz⟩ := pairs u bound v mem
  exact ban x z ⟨nx,lx,hx,vx,sx H⟩ ⟨nz,lz,hz,vz,sz H⟩
    (not_rejected no l px sx H) (not_rejected no l pz sz H) diff

set_option maxRecDepth 10000 in
theorem break_iff (a : Nat) : Breaks a ↔ ∀ y, Immortal y → Often y (Double y a) := by
  constructor
  · intro test y live s
    let n := 2*(s+y.log2+5173)+y.log2%2
    have big : y.log2+5173≤n := by unfold n; omega
    obtain ⟨d,l,e,m⟩ := Frame80.align (nonzero live) (show y.log2+324≤n by omega)
    have lp : y.log2+5173≤n+d := Nat.le_trans big (Nat.le_add_right _ _)
    have par : (n+d)%2=y.log2%2 := by unfold n; omega
    have wide : 257≤n+d := by omega
    obtain ⟨D,ok⟩ := FiniteTransfer.stabilize (2^(n+d+1))
    obtain ⟨x,nz,k,head,low,surv,sync⟩ := Frame80.synchronized (nonzero live)
      lp par (show code ∈ Odd80.codes by decide +kernel)
      (live (n+d-y.log2+max 99 D))
    have row : PhaseStep.Row (n+d) (headAt y (n+d)) x :=
      ⟨by rw [← k]; exact Nat.lt_log2_self,nz,k,low,head⟩
    have perm : Immortal x := ok x row.1 surv
    obtain ⟨i,b,z,w⟩ := break_forces test wide m row perm (s+98)
    have g := (shift_double x 98 a (i-98)).mpr (by rw [Nat.add_sub_of_le (by omega)]; exact w)
    have r : readBit (iter F 98 x) (i-98)=false := by
      rw [reading,Nat.add_sub_of_le (by omega)]; exact z
    rw [sync] at g r
    rw [reading] at r
    exact ⟨n+d-y.log2+98+(i-98),by omega,r,(shift_double _ _ _ _).mp g⟩
  intro all h _ M
  obtain ⟨H,f⟩ := finite_clear all (2^(4*M+2*radius a 1+1))
  refine ⟨M,1,H,Nat.le_refl _,?_⟩
  intro i j q _ lt lim _ _ _ _ _
  refine ⟨0,by decide,code,by decide +kernel,?_⟩
  rintro x z ⟨_,size,_,_,_⟩ _ ok _
  have small : x<2^(4*M+2*radius a 1+1) := Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (by omega))
  exact False.elim (ok (f x small))

theorem break_four : (∀ y, Immortal y → AllFour y) ↔ Breaks 6 ∧ Breaks 10 := by
  rw [four_screens, screens_iff, screens_iff, break_iff, break_iff]

theorem break_mass : MassDiverges ↔ Breaks 0 := by
  rw [break_iff,← finite_seeds_terminate_iff_mass_diverges]
  constructor
  · intro term y live
    obtain ⟨n,h⟩ := term y
    exact False.elim (h (live n))
  intro h y
  apply Classical.byContradiction
  intro bad
  have live : Immortal y := fun n => Classical.byContradiction (fun e => bad ⟨n,e⟩)
  obtain ⟨t,_,_,g,_⟩ := h y live 0
  have := sizeGap y t
  omega

#print axioms break_four
#print axioms break_mass
end MixedClock
