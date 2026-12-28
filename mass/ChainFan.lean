import ChainWords
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Adjacent MixedClock HeadBand
namespace Frame80
set_option maxHeartbeats 2000000

/-- One endpoint serves all prescribed histories and suffixes. -/
def Fan (i h D Y : Nat) :=
  ∀ u, u≤3 → ∀ w b : List Bool, Blocks w → (past w).length=74 →
    Blocks b → 74+b.length+8*u=D →
    ∃ x, trace x (74+b.length)=past w++b ∧ iter F (74+b.length) x=Y ∧
      x >>> (i+8*u-99)=h ∧ Immortal x

theorem fan {y i h : Nat} (live : Immortal y) (late : y.log2+8062≤i)
    (par : i%2=y.log2%2) (head : headAt y i=h) :
    ∃ D Y, 150≤D ∧ D≤158 ∧ D%2=0 ∧ Fan i h D Y := by
  let s := i-y.log2+150
  obtain ⟨j,hj,z,_⟩ := survivesTo_exists_reset_in_five_even_steps y (s/2) 1 (by decide) (live _)
  let D := 150+2*j
  let t := 2*(s/2+j)
  have eq : y.log2+t=i+D := by unfold t s D; omega
  have bounds : 150≤D ∧ D≤158 ∧ D%2=0 := by unfold D; omega
  have l := (atReset live (t:=t) z).2
  refine ⟨D,iter F t y,bounds.1,bounds.2.1,bounds.2.2,?_⟩
  intro u hu w b hw lw hb len
  have app : past (w++b)=past w++b := by simp [past,List.append_assoc]
  have le : (past (w++b)).length=74+b.length := by rw [app,List.length_append,lw]
  obtain ⟨x,tr,m,top⟩ := ChainBand.prescribe (nonzero live) (t:=t) (k:=i+8*u)
    (by omega) (by omega) (by omega) _ le
  have hi := (repeatHead live (show y.log2+324≤i by omega) u).trans head
  exact ⟨x,tr.trans app,m,top.trans hi,MassFrontier.extend (Odd80.combine hw hb) tr (by rw [m]; exact l)⟩

def SharpPair (i h r v D Y : Nat) :=
  ∃ x z, Framed i h v x ∧ Framed (i+8) h v z ∧ SplitAt x z r ∧
    meet8 x z (r-1) ∧ (∀ d, d+1<r → ¬meet8 x z d) ∧
    iter F D x=Y ∧ iter F (D-8) z=Y

theorem fan_pair {i h D Y : Nat} (wide : 99≤i) (rep : h∈reps)
    (l : 150≤D) (p : D%2=0) (all : Fan i h D Y)
    (u r : Nat) (hu : u≤2) (lo : 100≤r) (hi : r+8*u≤122) (even : r%2=0)
    (v : Nat) (mem : v∈Odd80.codes) :
    SharpPair (i+8*u) h r v (D-8*u) Y := by
  obtain ⟨w,hw,lw,init⟩ := Odd80.init mem
  obtain ⟨b,hb,lb,take⟩ := fill_even (n:=r-80) (by omega) (by omega)
  obtain ⟨c,hc,lc,_⟩ := fill_even (n:=D-8*u-r-12) (by omega) (by omega)
  have bx : Blocks (b++(short3++c)) := Odd80.combine hb (.six (.six (.six hc)))
  have bz : Blocks (b++(block10++c)) := Odd80.combine hb (.ten hc)
  have lx : 74+(b++(short3++c)).length=r+12+c.length := by
    rw [List.length_append,List.length_append,show short3.length=18 by rfl]; omega
  have lz : 74+(b++(block10++c)).length=r+4+c.length := by
    rw [List.length_append,List.length_append,show block10.length=10 by rfl]; omega
  obtain ⟨x,tx,mx,hx,ix⟩ := all u (by omega) _ _ hw lw bx (by omega)
  obtain ⟨z,tz,mz,hz,iz⟩ := all (u+1) (by omega) _ _ hw lw bz (by omega)
  rw [lx] at tx mx
  rw [lz] at tz mz
  rw [show i+8*(u+1)=i+8*u+8 by omega] at hz
  rw [← List.append_assoc] at tx tz
  obtain ⟨diff,m⟩ := face (r:=r) (by omega)
    (by rw [List.length_append,lw]; omega) tx tz (mx.trans mz.symm)
  have a : (b++(short3++c)).take 6=block6 := by
    rw [List.take_append,show 6-b.length=0 by omega,take]; simp
  have f : (b++(block10++c)).take 6=block6 := by
    rw [List.take_append,show 6-b.length=0 by omega,take]; simp
  have fx := framed_of_prefix (k:=i+8*u) (d:=r+12+c.length) (by omega) rep hx ix mem
    (by omega) lw init a (by simpa only [past,List.append_assoc] using tx)
  have fz := framed_of_prefix (k:=i+8*u+8) (d:=r+4+c.length) (by omega) rep hz iz mem
    (by omega) lw init f (by simpa only [past,List.append_assoc] using tz)
  refine ⟨x,z,fx,fz,diff,m,fun d e meet => Nat.not_le_of_gt e
    (cut8 (by omega) (ix _) (iz _) diff meet),?_,?_⟩
  · rwa [show D-8*u=r+12+c.length by omega]
  · rwa [show D-8*u-8=r+4+c.length by omega]
#print axioms fan_pair
end Frame80
