import ForkChain
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Adjacent MassFrontier MixedClock FiniteTransfer
namespace Frame80
set_option maxHeartbeats 2000000

def depth (N : Nat) := (8*N+8)/6
def ceiling (s N : Nat) := 4*s+160*2^(depth N)+102+10*depth N

theorem split_even {x z r : Nat} (lx : Immortal x) (lz : Immortal z)
    (e : SplitAt x z r) : r%2=0 := by
  by_cases a : r%2=0
  · exact a
  have b := (inward_distinction_wavefront_and_first_trace_diff x z r e.1 e.2).2.2
  have f := odd_read (h:=r) (by omega) (lx _)
  have g := odd_read (h:=r) (by omega) (lz _)
  change readBit x r=(!readBit z r) at b
  rw [f,g] at b
  contradiction

/-- Every chain can be restricted to exactly N+1 tests. The last
difference is always in the same eight-bit band, independent of N. -/
theorem normalized {k h y : Nat} (wide : 257≤k) (head : h∈reps)
    (row : PhaseStep.Row k h y) (live : Immortal y)
    (s N : Nat) (late : 5163≤s) (large : k≤s) :
    ∃ i j q, s≤i ∧ i<j ∧ j+8*N≤ceiling s N ∧ i%8=j%8 ∧
      j-i≤80*2^(depth N) ∧ 100≤q ∧ q≤106 ∧ q%2=0 ∧
      ∀ u, u≤N → ∀ v∈Odd80.codes, Twin (i+8*u) (j+8*u) h (q+8*(N-u)) v := by
  obtain ⟨a,b,r,w,c⟩ := chains wide head row live s (depth N) late large
  unfold Window at w
  have low : 99+8*N≤r := by unfold depth at w; omega
  obtain ⟨x,z,fx,fz,split⟩ := c 0 (by omega) code (by decide +kernel)
  have even : r%2=0 := by simpa using split_even fx.2.2.2.2 fz.2.2.2.2 split
  let m := (r-99-8*N)/8
  let q := r-8*m-8*N
  refine ⟨a+8*m,b+8*m,q,by omega,by omega,?_,by omega,by omega,
    by unfold q m; omega,by unfold q m; omega,by unfold q; omega,?_⟩
  · unfold ceiling m; omega
  intro u hi v hv
  have f := c (m+u) (by unfold m; omega) v hv
  rwa [show a+8*(m+u)=a+8*m+8*u by omega,show b+8*(m+u)=b+8*m+8*u by omega,
    show r-8*(m+u)=q+8*(N-u) by unfold q m; omega] at f

def FrameTo (k h v x H : Nat) := x≠0 ∧ x.log2=k ∧ x >>> (k-99)=h ∧
    x%2^80=v ∧ SurvivesTo x H

def BlockChain (s N H h : Nat) := ∀ i j q, s≤i → i<j → j+8*N≤ceiling s N →
    i%8=j%8 → j-i≤80*2^(depth N) → 100≤q → q≤106 → q%2=0 →
    ∃ u, u≤N ∧ ∃ v∈Odd80.codes, ∀ x z,
      FrameTo (i+8*u) h v x H → FrameTo (j+8*u) h v z H →
      ¬SplitAt x z (q+8*(N-u))

theorem block_iff : MassDiverges ↔
    ∀ h∈reps, ∀ M, ∃ s N H, M≤s ∧ BlockChain s N H h := by
  constructor
  · intro md h _ M
    obtain ⟨H,ok⟩ := stabilize (2^(ceiling M 1+1))
    refine ⟨M,1,H,Nat.le_refl _,?_⟩
    intro i j q _ lt lim _ _ _ _ _
    refine ⟨0,by decide,code,by decide +kernel,?_⟩
    rintro x z ⟨_,size,_,_,surv⟩ _ _
    have small : x<2^(ceiling M 1+1) := Nat.lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨D,dead⟩ := finite_seeds_terminate_iff_mass_diverges.mpr md x
    exact dead (ok x small surv D)
  intro screens
  apply Classical.byContradiction
  intro bad
  obtain ⟨k,h,y,wide,head,res,_,live⟩ := combined_failure.mp bad
  obtain ⟨s,N,H,l,test⟩ := screens h head (k+5163)
  obtain ⟨i,j,q,e,f,g,a,b,c,d,even,pairs⟩ := normalized wide head res.1 live s N (by omega) (by omega)
  obtain ⟨u,hi,v,hv,ban⟩ := test i j q e f g a b c d even
  obtain ⟨x,z,⟨nx,lx,hx,vx,sx⟩,⟨nz,lz,hz,vz,sz⟩,diff⟩ := pairs u hi v hv
  exact ban x z ⟨nx,lx,hx,vx,sx H⟩ ⟨nz,lz,hz,vz,sz H⟩ diff
#print axioms normalized
#print axioms block_iff
end Frame80
