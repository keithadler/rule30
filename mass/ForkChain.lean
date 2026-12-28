import ForkCriterion
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Adjacent MassFrontier MixedClock
namespace Frame80
set_option maxHeartbeats 2000000

def FromTail (y s x : Nat) := ∃ d t, d≤98 ∧ s≤t ∧ iter F d x=iter F t y

def Sourced (y s i j h r v : Nat) := ∃ x z,
  Framed i h v x ∧ Framed j h v z ∧ SplitAt x z r ∧ FromTail y s x ∧ FromTail y s z

theorem forget {y s i j h r v : Nat} (a : Sourced y s i j h r v) : Twin i j h r v := by
  obtain ⟨x,z,f,g,p,_⟩ := a
  exact ⟨x,z,f,g,p⟩

/-- A shared segment ending in a different readout can be preceded by
the same prescribed prefix at every compatible reset inside it. -/
theorem sourced_reset {s : Nat} {k h y a b L d : Nat} (wide : 257≤k) (head : h∈reps)
    (row : PhaseStep.Row k h y) (live : Immortal y)
    (late : 5163≤a) (lt : a<b) (phase : b%8=a%8)
    (za : readBit y a=false) (zb : readBit y b=false)
    (same : ∀ i, i<L → readBit y (a+i)=readBit y (b+i))
    (ne : readBit y (a+L) ≠ readBit y (b+L))
    (align : a%8=d%8) (lo : 90≤d) (hi : d≤98) (start : s≤a) :
    ∀ v∈Odd80.codes, Sourced y s (k+a-d) (k+b-d) h (d+L) v := by
  have even := (atReset live za).1
  have ed : d%2=0 := by omega
  intro v mem
  obtain ⟨tail,ht,lenT,first⟩ := Odd80.tail lo (by omega) ed
  obtain ⟨w,hw,lw,init⟩ := Odd80.init mem
  have len : (past (w++tail)).length=d := by
    rw [show past (w++tail)=past w++tail by simp [past,List.append_assoc],List.length_append,lw,lenT]
  obtain ⟨x,tx,mx,hx,ix⟩ := rewind wide head row live (by omega) za align lo
    (by omega) _ (Odd80.combine hw ht) len
  obtain ⟨z,tz,mz,hz,iz⟩ := rewind wide head row live (by omega) zb (phase.trans align) lo
    (by omega) _ (Odd80.combine hw ht) len
  refine ⟨x,z,framed_of_prefix (by omega) head hx ix mem lo lw init first tx,
    framed_of_prefix (by omega) head hz iz mem lo lw init first tz,?_,⟨d,a,hi,start,mx⟩,⟨d,b,hi,by omega,mz⟩⟩
  apply spatial
  · rw [trace_add x d,trace_add z d,tx,tz,mx,mz]
    congr 1
    apply List.ext_getElem
    · simp [trace_length]
    intro i f _
    rw [trace_length] at f
    rw [trace_getElem _ _ _ f,trace_getElem _ _ _ f]
    exact (reading _ _ _).trans ((same i f).trans (reading _ _ _).symm)
  · rwa [← reading,← reading z,mx,mz,reading,reading]

theorem after_reset {k h y a b L d : Nat} (wide : 257≤k) (head : h∈reps)
    (row : PhaseStep.Row k h y) (live : Immortal y)
    (late : 5163≤a) (lt : a<b) (phase : b%8=a%8)
    (za : readBit y a=false) (zb : readBit y b=false)
    (same : ∀ i, i<L → readBit y (a+i)=readBit y (b+i))
    (ne : readBit y (a+L) ≠ readBit y (b+L))
    (align : a%8=d%8) (lo : 90≤d) (hi : d≤98) :
    ∀ v∈Odd80.codes, Twin (k+a-d) (k+b-d) h (d+L) v := by
  intro v mem
  exact forget (sourced_reset wide head row live late lt phase za zb same ne align lo hi
    (Nat.le_refl a) v mem)

def Chain (i j h r : Nat) :=
  ∀ u, 8*u+99≤r → ∀ v∈Odd80.codes, Twin (i+8*u) (j+8*u) h (r-8*u) v

theorem sourced_slide {k h y a b L d : Nat} (wide : 257≤k) (head : h∈reps)
    (row : PhaseStep.Row k h y) (live : Immortal y)
    (late : 5163≤a) (lt : a<b) (phase : b%8=a%8)
    (za : readBit y a=false) (zb : readBit y b=false)
    (same : ∀ i, i<L → readBit y (a+i)=readBit y (b+i))
    (ne : readBit y (a+L) ≠ readBit y (b+L))
    (align : a%8=d%8) (lo : 90≤d) (hi : d≤96) :
    ∀ u, 8*u+99≤d+L → ∀ v∈Odd80.codes, Sourced y a (k+a-d+8*u) (k+b-d+8*u) h (d+L-8*u) v := by
  intro u bound
  by_cases zero : u=0
  · subst u
    simpa using sourced_reset wide head row live late lt phase za zb same ne align lo (by omega) (Nat.le_refl a)
  have even := (atReset live za).1
  let s := a+8*u+90-d
  obtain ⟨j,hj,reset,_,_⟩ := survivesTo_exists_reset_in_five_even_steps y (s/2) 1 (by decide) (live _)
  let q := 8*u+90+2*j-d
  let c := 90+2*j
  have eq : 2*(s/2+j)=a+q := by unfold q s; omega
  have aq : readBit y (a+q)=false := by rw [← eq]; exact reset
  have small : q<L := by unfold q; omega
  have bq : readBit y (b+q)=false := (same q small).symm.trans aq
  have hq : ∀ i, i<L-q → readBit y (a+q+i)=readBit y (b+q+i) := by
    intro i il
    rw [Nat.add_assoc,Nat.add_assoc]
    exact same _ (by omega)
  have nq : readBit y (a+q+(L-q)) ≠ readBit y (b+q+(L-q)) := by
    rwa [show a+q+(L-q)=a+L by omega,show b+q+(L-q)=b+L by omega]
  have test := sourced_reset (s:=a) wide head row live (a:=a+q) (b:=b+q) (d:=c)
    (by omega) (by omega) (by omega) aq bq hq nq (by unfold q c; omega)
    (by unfold c; omega) (by unfold c; omega) (by omega)
  rwa [show k+(a+q)-c=k+a-d+8*u by unfold q c; omega,
       show k+(b+q)-c=k+b-d+8*u by unfold q c; omega,
       show c+(L-q)=d+L-8*u by unfold q c at *; omega] at test

theorem slide {k h y a b L d : Nat} (wide : 257≤k) (head : h∈reps)
    (row : PhaseStep.Row k h y) (live : Immortal y)
    (late : 5163≤a) (lt : a<b) (phase : b%8=a%8)
    (za : readBit y a=false) (zb : readBit y b=false)
    (same : ∀ i, i<L → readBit y (a+i)=readBit y (b+i))
    (ne : readBit y (a+L) ≠ readBit y (b+L))
    (align : a%8=d%8) (lo : 90≤d) (hi : d≤96) :
    Chain (k+a-d) (k+b-d) h (d+L) := by
  intro u bound v mem
  exact forget (sourced_slide wide head row live late lt phase za zb same ne align lo hi
    u bound v mem)

theorem chains {y k h : Nat} (wide : 257≤k) (head : h∈reps)
    (row : PhaseStep.Row k h y) (live : Immortal y)
    (s n : Nat) (late : 5163≤s) (large : k≤s) :
    ∃ i j r, Window s n i j r ∧ Chain i j h r := by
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
  apply slide wide head row live (by omega) lt phase za zb (agreement live za zb e) _ align lo hi
  have o := offset e
  rw [show a+(atGap y a n-a+6)=atGap y a n+6 by omega,
      show b+(atGap y a n-a+6)=atGap y b n+6 by omega]
  intro eq
  apply ne
  unfold gap
  rw [eq]
#print axioms chains
end Frame80
