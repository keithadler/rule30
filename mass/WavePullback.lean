import HeaderStop
import GapOrbit
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier Repeat84
namespace CountLift.Header.Pullback
open Spatial
set_option maxHeartbeats 3000000

/-- Shift the origin to bit 1, a live bit. -/
def w (i : Nat) := wave.testBit ((i+1)%84)

def Match (X a n : Nat) := ∀ i, i<n → X.testBit (a+i)=w i

theorem rule (j : Nat) : xor (w (j+15)) (w j || w (j+1))=w (j+1+1) := by
  have check : ∀ i : Fin 84,
      xor (w (i.val+15)) (w i.val || w (i.val+1))=w (i.val+1+1) := by decide +kernel
  have h := check ⟨j%84,by omega⟩
  simp only [w,Nat.add_assoc,Nat.mod_add_mod] at h ⊢
  exact h

def pull (a b : Bool) : Nat → Bool × Bool
  | 0 => (a,b)
  | i+1 =>
    let p := pull a b i
    (p.2, xor (w i) (p.1 || p.2))

theorem sync : ∀ a b, pull a b 15=(w 0,w 1) := by decide +kernel

theorem inverse (X j : Nat) (pos : 0<j) :
    X.testBit (j+1)=xor ((F X).testBit j) (X.testBit (j-1) || X.testBit j) := by
  rw [F_testBit,ite_eq_right (by omega : j≠0)]
  cases X.testBit j <;> cases X.testBit (j-1) <;> cases X.testBit (j+1) <;> rfl

theorem recovery {X a n : Nat} (pos : 0<a) (h : Match (F X) a n)
    (j : Nat) (le : j≤n) :
    pull (X.testBit (a-1)) (X.testBit a) j=(X.testBit (a+j-1),X.testBit (a+j)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pull,ih (by omega),← h j (by omega)]
    change (X.testBit (a+j),xor ((F X).testBit (a+j)) (X.testBit (a+j-1) || X.testBit (a+j))) = _
    rw [← inverse X (a+j) (by omega),show a+(j+1)-1=a+j by omega, Nat.add_assoc]

theorem back {X a n : Nat} (pos : 0<a) (h : Match (F X) a n) :
    Match X (a+14) (n-13) := by
  intro i hi
  have seed := recovery pos h
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases i with
    | zero =>
      have e := seed 14 (by omega)
      have check : ∀ b c, (pull b c 14).2=w 0 := by decide +kernel
      exact (congrArg Prod.snd e).symm.trans (check _ _)
    | succ i =>
      cases i with
      | zero =>
        have e := seed 15 (by omega)
        exact (congrArg Prod.snd e).symm.trans (congrArg Prod.snd (sync _ _))
      | succ j =>
        change X.testBit (a+14+(j+1)+1)=_
        rw [inverse _ _ (by omega),show a+14+(j+1)-1=a+14+j by omega,
            ih j (by omega) (by omega),ih (j+1) (by omega) (by omega),
            show a+14+(j+1)=a+(j+15) by omega,h _ (by omega)]
        exact rule j

theorem rewind {Y t k : Nat} (h : Match (iter F t Y) 1 (k-1)) (n : Nat) (le : n≤t) :
    Match (iter F (t-n) Y) (1+14*n) (k-1-13*n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have p := ih (by omega)
    rw [show t-n=t-(n+1)+1 by omega,iter] at p
    rw [show 1+14*(n+1)=1+14*n+14 by omega,show k-1-13*(n+1)=k-1-13*n-13 by omega]
    exact back (by omega) p

theorem initial (X : Nat) : Match X 1 (departure X-1) := by
  intro i hi
  unfold w
  rw [Nat.add_comm 1]
  exact (scan_spec X (84*(X.log2+1)+2)).2.1 _ (by unfold departure at hi;omega)

/-- By pulling back the periodic interval, a live cell would otherwise
sit beyond the top of the earlier finite row. -/
theorem slope {Y t : Nat} (nz : Y≠0) (late : Y.log2<14*t) :
    15*departure (iter F t Y) ≤ 13*(Y.log2+t)+197 := by
  let n := (Y.log2+t+14)/15
  have h : n≤t ∧ Y.log2+t≤15*n ∧ 15*n≤Y.log2+t+14 := by unfold n;omega
  have a := rewind (k:=departure (iter F t Y)) (initial _) n h.1
  have top := (Rule30PeriodTwoWidth13.iter_top Y nz (t-n)).1
  apply Nat.le_of_not_gt
  intro bad
  have f := a 0 (by omega)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le top (Nat.pow_le_pow_right (by decide) (by omega)))] at f
  exact absurd f (by decide)
#print axioms slope

/-- No survival hypothesis. After this age, touching the header is impossible. -/
theorem avoids {Y t : Nat} (nz : Y≠0) (late : Y.log2<14*t)
    (wide : 41342≤Y.log2+t) :
    departure (iter F t Y)+5500≤Y.log2+t := by
  have := slope nz late
  omega

theorem against {X a d k : Nat} (h : Match X a k)
    (band : X >>> (a+d) ∈ MarkerBand.band) (l : d<15) :
    15*k≤13*d+118 := by
  have chk : MarkerBand.band.all (fun x => (List.range 15).all fun b =>
      (List.range 11).any fun j =>
        decide (15*(b+j)≤13*b+118) && (x.testBit j != w (b+j)))=true := by decide +kernel
  obtain ⟨j,_,e⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp chk _ band)
    d (List.mem_range.mpr l))
  simp only [Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_shiftRight,bne_iff_ne,Nat.add_assoc] at e
  apply Nat.le_of_not_gt
  intro bad
  exact e.2 (h _ (by omega))

/-- If the header was present from the start the bound is effective much earlier. -/
theorem framed {Y c r t : Nat} (mem : c∈MarkerBand.band)
    (top : Y >>> (r+50)=iterR 50 c) (late : r+49≤14*t) :
    15*departure (iter F t Y)≤13*(r+t)+770 := by
  let n := (r+49+t)/15
  let d := r+49+t-15*n
  have s : n≤t ∧ d<15 ∧ 15*n+d=r+49+t := by unfold d n;omega
  have a := rewind (k:=departure (iter F t Y)) (initial _) n s.1
  have h := band mem top (t-n)
  rw [show r+50+(t-n)=1+14*n+d by omega] at h
  have := against a h s.2.1
  omega

theorem early {Y c r t : Nat} (mem : c∈MarkerBand.band)
    (top : Y >>> (r+50)=iterR 50 c) (lo : 14*t≤r+49) :
    t+departure (iter F t Y)≤r+60 := by
  have a := rewind (k:=departure (iter F t Y)) (initial _) t (Nat.le_refl t)
  rw [Nat.sub_self,iter] at a
  let d := r+49-14*t
  have b := band mem top 0
  rw [Nat.add_zero,iter] at b
  have test : MarkerBand.band.all (fun h => (List.range 84).all fun u =>
      (List.range 11).any fun j => h.testBit j != wave.testBit ((u+j)%84))=true := by decide +kernel
  obtain ⟨j,l,diff⟩ := List.any_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp test _ b) ((d+1)%84) (List.mem_range.mpr (by omega)))
  rw [List.mem_range] at l
  simp only [Nat.testBit_shiftRight,bne_iff_ne,Nat.mod_add_mod] at diff
  apply Nat.le_of_not_gt
  intro bad
  have g := a (d+j) (by unfold d;omega)
  unfold w at g
  rw [show 1+14*t+(d+j)=r+50+j by unfold d;omega,show d+j+1=d+1+j by omega] at g
  exact diff g

#print axioms avoids
#print axioms framed
#print axioms early
end CountLift.Header.Pullback
