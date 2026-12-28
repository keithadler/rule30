import ChainSlope
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Frame80 MixedClock Rule30LateTwins Adjacent FiniteTransfer
namespace FiniteRun
set_option maxHeartbeats 3000000

/-- A single row R at the first comparison time determines the later
comparison rows of the entire chain. -/
def Common (i j q h N H : Nat) := ∃ R,
  ∀ u, u≤N → ∀ v∈Odd80.codes, ∃ x z,
    FrameTo (i+8*u) h v x H ∧ FrameTo (j+8*u) h v z H ∧
    SplitAt x z (q+8*(N-u)) ∧ Settled (i+8*u) x ∧ Settled (j+8*u) z ∧
    iter F 98 x=iter F (8*u) R ∧ iter F 98 z=iter F (j-i+8*u) R

theorem from_tail {y s i x : Nat} (nz : y≠0) (late : 5163≤s)
    (nx : x≠0) (size : x.log2=i) (src : FromTail y s x) :
    Settled i x ∧ iter F 98 x=iter F (i+98-y.log2) y := by
  obtain ⟨d,t,le,l,e⟩ := src
  have top := Top_iter (top_log2 nx) d
  rw [size,e] at top
  have a := Top_unique top (Top_iter (top_log2 nz) t)
  have m : iter F 98 x=iter F (i+98-y.log2) y := by
    rw [show 98=d+(98-d) by omega,iter_F_add,e,← iter_F_add]
    congr 1; omega
  refine ⟨?_,m⟩
  unfold Settled
  rw [m]
  exact History.g1200.2 y nz _ _ (by omega) (by omega)

theorem bounds {i j q h N H : Nat} (wide : 1101≤i) (lt : i<j) (phase : i%8=j%8)
    (lo : 100≤q) (long : q+8*N+24≤H) (all : Common i j q h N H) :
    i+16≤j ∧ q+8*N+989≤j := by
  obtain ⟨R,pairs⟩ := all
  obtain ⟨x,z,fx,fz,d,a,b,mx,mz⟩ := pairs 0 (by omega) code (by decide +kernel)
  have high := upper (by omega) (by omega) (by omega) a b d
  refine ⟨?_,by omega⟩
  apply Classical.byContradiction
  intro bad
  have m : iter F 106 x=iter F 98 z := by
    rw [show 106=98+8 by decide,iter_F_add,mx,← iter_F_add,mz,
        show j-i=8 by omega]
  exact link_break (by omega) (survivesTo_mono (by omega) fx.2.2.2.2)
    (survivesTo_mono (by omega) fz.2.2.2.2) m d

def Broken (h s N H : Nat) :=
  ∀ i j q, s≤i → i+16≤j → j+8*N≤4*s+2*radius 0 N →
    i%8=j%8 → j-i≤radius 0 N → 100≤q → q≤106 → q%2=0 →
    q+8*N+989≤j → ¬Common i j q h N H

theorem mass_iff : MassDiverges ↔ ∀ h∈reps, ∀ M,
    ∃ s N H, M≤s ∧ 130+8*N≤H ∧ Broken h s N H := by
  constructor
  · intro md h _ M
    obtain ⟨D,f⟩ := stabilize (2^(4*M+2*radius 0 1+1))
    refine ⟨M,1,D+138,Nat.le_refl _,by omega,?_⟩
    rintro i j q _ lt lim _ _ _ _ _ _ ⟨R,all⟩
    obtain ⟨x,z,⟨_,size,_,_,surv⟩,_⟩ := all 0 (by omega) code (by decide +kernel)
    have small : x<2^(4*M+2*radius 0 1+1) :=
      Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨H,d⟩ := finite_seeds_terminate_iff_mass_diverges.mpr md x
    exact d (f x small (survivesTo_mono (by omega) surv) H)
  intro checks
  apply Classical.byContradiction
  intro bad
  obtain ⟨k,h,y,wide,head,res,_,live⟩ := frontier265.mp bad
  obtain ⟨s,N,H,lo,long,test⟩ := checks h head (k+5163)
  have no : After y 0 s := by
    rintro t _ _ ⟨a,_⟩
    have := sizeGap y t
    omega
  obtain ⟨t,i,j,q,l,r,e,f,g,sep,a,b,ev,pairs⟩ :=
    tight (by omega) head res.1 live no N (by omega) (by omega)
  have all : Common i j q h N H := by
    refine ⟨iter F (i+98-y.log2) y,?_⟩
    intro u hu v hv
    obtain ⟨x,z,⟨nx,lx,hx,vx,sx⟩,⟨nz,lz,hz,vz,sz⟩,diff,px,pz⟩ := pairs u hu v hv
    obtain ⟨ax,mx⟩ := from_tail (nonzero live) (by omega) nx lx px
    obtain ⟨az,mz⟩ := from_tail (nonzero live) (by omega) nz lz pz
    refine ⟨x,z,⟨nx,lx,hx,vx,sx H⟩,⟨nz,lz,hz,vz,sz H⟩,diff,ax,az,?_,?_⟩
    · rw [mx,← iter_F_add,show i+8*u+98-y.log2=i+98-y.log2+8*u by rw [res.1.2.2.1]; omega]
    · rw [mz,← iter_F_add,show j+8*u+98-y.log2=i+98-y.log2+(j-i+8*u) by rw [res.1.2.2.1]; omega]
  have cap := bounds (by omega) e g a (by omega) all
  exact test i j q r cap.1 f g sep a b ev cap.2 all

theorem common16 {i h N H : Nat} (wide : 1209≤i) (head : h∈reps)
    (room : max H 124+8*N+1032≤i) : Common i (i+16) 100 h N H := by
  obtain ⟨Y,orb,all⟩ := build head wide room
  refine ⟨iter F (98-delay N) Y,?_⟩
  intro u hu v hv
  obtain ⟨x,z,fx,fz,d,mx,mz⟩ := all u hu v hv
  have weaken {k x : Nat} (f : FrameTo k h v x (horizon H (N-u))) : FrameTo k h v x H :=
    ⟨f.1,f.2.1,f.2.2.1,f.2.2.2.1,survivesTo_mono (by unfold horizon; omega) f.2.2.2.2⟩
  have := delay_range N
  refine ⟨x,z,weaken fx,weaken fz,d,at98 wide orb mx,?_,?_,?_⟩
  · rw [show i+16+8*u=i+8*(u+2) by omega]
    exact at98 wide orb (by rw [mz,show 8*(u+2)+98=8*u+114 by omega])
  · rw [mx,← iter_F_add,show 8*u+98-delay N=98-delay N+8*u by omega]
  · rw [mz,← iter_F_add,show 8*u+114-delay N=98-delay N+(i+16-i+8*u) by omega]

theorem required {s N H h : Nat} (head : h∈reps) (late : 1209≤s)
    (time : 130+8*N≤H) (test : Broken h s N H) :
    4*s+2*radius 0 N < H+16*N+1048 := by
  apply Classical.byContradiction
  intro bad
  have pos : 16≤radius 0 N := by
    have := index_bound 0 0 0 (8*N+3)
    unfold radius; omega
  let i := 4*s+2*radius 0 N-16-8*N
  have a : s≤i := by unfold i; omega
  have b : max H 124+8*N+1032≤i := by unfold i;omega
  exact test i (i+16) 100 a (by omega) (by unfold i;omega) (by omega)
    (by omega) (by decide) (by decide) (by decide) (by omega) (common16 (by omega) head b)
#print axioms mass_iff
#print axioms required
end FiniteRun
