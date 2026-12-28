import OuterWave
import TenFrontier
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier Adjacent Frame80 Endpoint FiniteTransfer Continuation
open ParallelTrace PackedHeads Repeat84 WaveReturn
namespace CountLift.Header.Run
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 8192
open MixedClock
def span (m : Nat) := 84*(2^66*m+1)
theorem mixed {m y q : Nat} (l : span m+32≤q) (h : q≤span m+47)
    (tip : y >>> q∈heads) (same : ∀ t, t<span m → readBit y t=clock t) :
    ¬SurvivesTo y (span m+66) := by
  let j := 84*(2^66*m)
  have e : span m=j+84 := by unfold span j;omega
  obtain ⟨x,eq⟩ : ∃ x, y=rep wave (2^66*m+1) x :=
    ⟨_,identify (by omega) same⟩
  rw [eq] at tip ⊢
  have b := high (2^66*m+1) x (q-span m)
  rw [show 84*(2^66*m+1)+(q-span m)=q by change span m+_=q;omega] at b
  rw [b] at tip
  rw [show span m+66=84*(2^66*m)+(84+66) by unfold span;omega,WaveReturn.transfer]
  apply CountLift.Header.Run.bounded (q:=84*1+(q-span m)) (by omega) (by omega)
  · rwa [high]
  exact fun i hi => wave_read 0 _ _ (by omega)
theorem second {y c : Nat} (live : SurvivesTo y (c+66)) (zero : readBit y 0=false)
    (miss : ∃ i, i<c ∧ readBit y i≠clock i) : FirstTen.NextTen y c := by
  obtain ⟨i,lt,bad⟩ := miss
  let P (t : Nat) := readBit y t ≠ clock t
  have least (n : Nat) (hn : P n) : ∃ t, t≤n ∧ P t ∧ ∀ u, u<t → ¬P u := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases e : ∃ u, u<n ∧ P u
      · obtain ⟨u,ltu,p⟩ := e
        obtain ⟨t,l,b,hb⟩ := ih u ltu p
        exact ⟨t,by omega,b,hb⟩
      exact ⟨n,Nat.le_refl _,hn,fun u l p => e ⟨u,l,p⟩⟩
  obtain ⟨t,bound,b,prior⟩ := least i bad
  unfold P at b
  have before (u : Nat) (l : u<t) : readBit y u=clock u :=
    Classical.byContradiction (prior u l)
  have pos : 0<t := by
    apply Classical.byContradiction
    intro h
    have et : t=0 := by omega
    rw [et,zero] at b
    exact b rfl
  let a := (t-1)/6*6
  have z := before a (by unfold a; omega)
  rw [show clock a=false by simp [clock,a]] at z
  have l : SurvivesTo y (a+11) := survivesTo_mono (by unfold a;omega) live
  have e := gap_spec l z (t-a) (by unfold gap a; split <;> omega)
  rw [show a+(t-a)=t by unfold a; omega] at e
  rw [e] at b
  have g : gap y a=6 ∨ gap y a=10 := by unfold gap; split <;> simp
  unfold clock at b
  have mismatch : ¬ (0<t-a ∧ t-a<gap y a ↔ t%6 ≠ 0) := fun e => b (by simp only [e])
  refine ⟨a,?_,z,?_,fun u hu => before u (by unfold a at *; omega)⟩ <;>
    unfold a at * <;> omega

theorem cycle16 {c : Nat} (mem : c ∈ MarkerBand.band) (u : Nat) :
    iterR (16*u) c=c := by
  have check : MarkerBand.band.all (fun x => decide (iterR 16 x=x))=true := by decide +kernel
  have e := of_decide_eq_true (List.all_eq_true.mp check c mem)
  induction u with
  | zero => rfl
  | succ u ih => rw [Nat.mul_succ,iterR_add,ih,e]

theorem force {m Y b c r j : Nat} (tip : b∈tips) (fit : Fits b c)
    (top : Y >>> (r+50)=iterR 50 c) (align : j%16=0)
    (lo : span m+32≤r+50+j) (hi : r+50+j≤span m+47)
    (z : readBit Y j=false) (ok : SurvivesTo Y (j+(span m+66))) :
    FirstTen.NextTen (iter F j Y) (span m) := by
  have h : iter F j Y >>> (r+50+j) ∈ heads := by
    rw [iter_F_shiftRight,top,← iterR_add,show 50+j=16*(j/16)+50 by omega,
      iterR_add,cycle16 fit.1,show 50=16*3+2 by decide,iterR_add,cycle16 fit.1]
    have a := member tip fit
    rw [show 66=16*4+2 by decide,iterR_add,cycle16 fit.1] at a
    exact a
  have a := survivesTo_shift_at_even_zero Y (j/2) (span m+66)
  rw [show 2*(j/2)=j by omega] at a
  have s := (a ok z).1
  apply second s z
  apply Classical.byContradiction
  intro ne
  exact CountLift.Header.Run.mixed lo hi h
    (fun i l => Classical.byContradiction fun no => ne ⟨i,l,no⟩) s

#print axioms force

def level (p m : Nat) := span m-34+(p+14)%16

theorem levels {p : Nat} (hp : p<16) (m : Nat) :
    m≤level p m ∧ level p m%16=p ∧
    span m+32≤level p m+50+16 ∧ level p m+50+16≤span m+47 := by
  unfold level span
  simp only [show (2:Nat)^66=73786976294838206464 by decide]
  omega

theorem endpoint {b c Y p m : Nat} (tip : b∈tips) (fit : Fits b c) (hp : p<16)
    (top : Y >>> (level p m+50)=iterR 50 c) (low : Y%2^22=0x364116)
    (ok : SurvivesTo Y (span m+82)) :
    FirstTen.NextTen (iter F 16 Y) (span m) := by
  have z : readBit Y 16=false := by
    have e := congrArg (fun w : List Bool => w[16]?) ((bits Y).mpr low)
    simp only [List.getElem?_eq_getElem (by rw [trace_length];decide :
      16<(trace Y 22).length),trace_getElem _ _ _ (by decide : 16<22)] at e
    exact Option.some.inj e
  have a := levels hp m
  exact force tip fit top (by decide) a.2.2.1 a.2.2.2 z (by rwa [show 16+(span m+66)=span m+82 by omega])

theorem late {b c p : Nat} (tip : b∈tips) (fit : Fits b c) (hp : p<16) (M : Nat) :
    ∃ r, M≤r ∧ r%16=p ∧ ∀ Y : Nat, Y >>> (r+50)=iterR 50 c → Y%2^22=0x364116 →
      (∀ t, t<r+34 → readBit Y (16+t)=clock t) → ¬ SurvivesTo Y (r+116) := by
  have h := levels hp M
  refine ⟨level p M,h.1,h.2.1,?_⟩
  intro Y top low six ok
  obtain ⟨j,l,z,g,_⟩ := endpoint tip fit hp top low (survivesTo_mono (by omega) ok)
  rw [reading,six j (by omega)] at z
  have div : j%6=0 := by apply Classical.byContradiction;intro bad; simp [clock,bad] at z
  unfold gap at g
  rw [reading,six _ (by omega),show clock (j+6)=false by simp [clock,div]] at g
  contradiction

#print axioms endpoint
#print axioms late
end CountLift.Header.Run
