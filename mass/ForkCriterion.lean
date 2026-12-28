import ForkRewind
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Adjacent MassFrontier MixedClock
namespace Frame80
set_option maxHeartbeats 2000000

def Twin (i j h r v : Nat) := ∃ x z, Framed i h v x ∧ Framed j h v z ∧ SplitAt x z r

def Window (s n i j r : Nat) :=
  s≤i ∧ i<j ∧ j≤4*s+160*2^n ∧ j-i≤80*2^n ∧ i%8=j%8 ∧
  96+6*n≤r ∧ r≤102+10*n

theorem twins {y k h : Nat} (wide : 257≤k) (head : h∈reps)
    (row : PhaseStep.Row k h y) (live : Immortal y)
    (s n : Nat) (late : 5163≤s) (large : k≤s) :
    ∃ i j r, Window s n i j r ∧ ∀ v∈Odd80.codes, Twin i j h r v := by
  obtain ⟨a,b,la,lt,sep,phase,za,zb,e,cap,ne⟩ := fork_window row.2.1 s 8 n (by decide) (live _)
  have even := (atReset live za).1
  let d := 90+(a-90)%8
  have lo : 90≤d := by unfold d; omega
  have hi : d≤96 := by unfold d; omega
  have align : a%8=d%8 := by unfold d; omega
  have ed : d%2=0 := by omega
  have sa := span y a n
  have sb := span y b n
  unfold limit at cap
  rw [row.2.2.1] at cap
  refine ⟨k+a-d,k+b-d,d+(atGap y a n-a+6),?_,?_⟩
  · unfold Window
    omega
  intro v mem
  obtain ⟨tail,ht,lenT,first⟩ := Odd80.tail lo (by omega) ed
  obtain ⟨w,hw,lw,init⟩ := Odd80.init mem
  have len : (past (w++tail)).length=d := by
    rw [show past (w++tail)=past w++tail by simp [past,List.append_assoc],List.length_append,lw,lenT]
  obtain ⟨x,tx,mx,hx,ix⟩ := rewind wide head row live (by omega) za align lo
    (by omega) _ (Odd80.combine hw ht) len
  obtain ⟨z,tz,mz,hz,iz⟩ := rewind wide head row live (by omega) zb (phase.trans align) lo
    (by omega) _ (Odd80.combine hw ht) len
  exact ⟨x,z,framed_of_prefix (by omega) head hx ix mem lo lw init first tx,
    framed_of_prefix (by omega) head hz iz mem lo lw init first tz,
    split_suffix live za zb e ne (tx.trans tz.symm) mx mz⟩

theorem twin_iff : ¬MassDiverges ↔
    ∃ h∈reps, ∃ S, ∀ s, S≤s → ∀ n, ∃ i j r, Window s n i j r ∧
      ∀ v∈Odd80.codes, Twin i j h r v := by
  constructor
  · intro fail
    obtain ⟨k,h,y,wide,head,res,_,live⟩ := combined_failure.mp fail
    exact ⟨h,head,k+5163,fun s late n => twins wide head res.1 live s n (by omega) (by omega)⟩
  · rintro ⟨h,_,S,all⟩ md
    obtain ⟨i,j,r,_,pair⟩ := all S (Nat.le_refl _) 0
    obtain ⟨x,z,fx,_⟩ := pair code (by decide +kernel)
    obtain ⟨H,dead⟩ := finite_seeds_terminate_iff_mass_diverges.mpr md x
    exact dead (fx.2.2.2.2 H)
#print axioms twin_iff
end Frame80
