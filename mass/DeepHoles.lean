import DeepMass
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier
namespace DiagonalLedger
set_option maxHeartbeats 1200000

/-- A horizontal pair of white cells at bits 8 and 9, at tick m−8. -/
def hole (Y m : Nat) := !(D Y m 8 || D Y (m+1) 9)
def holes (Y a n : Nat) := acc (fun j => b (hole Y j)) a n
def interiorMass (Y t w : Nat) : Int := (mass Y t w : Int) - mass Y t 9

theorem localCount {Y m : Nat} (nz : Y≠0) (late : Y.log2+1<m) :
    b (D Y (m+1) 9)+b (carry Y (m+1) 9)+b (hole Y m)=1 := by
  have h := law (m:=m) nz (by omega) 8
  change b (D Y (m+1) 9)+b (D Y m 8 && D Y (m+1) 8)+b (!(D Y m 8 || D Y (m+1) 9))=1
  rw [h]
  cases D Y m 8 <;> cases D Y (m+1) 9 <;> rfl

theorem zeroHoles {Y a n H : Nat} (live : SurvivesTo Y H) (nz : Y≠0)
    (lo : Y.log2+1<a) (l : 9≤a) (hi : a+n<H) : holes Y a n=0 := by
  unfold holes acc
  induction n with
  | zero => rfl
  | succ n ih =>
    have p := localCount (m:=a+n) nz (by omega)
    have q := flux (m:=a+n) live (by omega) (by omega)
    rw [sum,ih (by omega)]
    change 0 + b (hole Y (a+n))=0
    omega

theorem prefixCount {Y a : Nat} (nz : Y≠0) (lo : Y.log2+1<a) (n : Nat) :
    2*mass Y (a+n) 9 + newCells Y a n 9 + n + b (carry Y a 9) =
    2*mass Y a 9 + ones Y a n + 2*bonds Y a n 9 + b (carry Y (a+n) 9) + holes Y a n := by
  unfold newCells ones bonds holes acc
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    have e := (totals (m:=a+n) nz (by omega) 9).1
    have f := localCount (m:=a+n) nz (by omega)
    have u : D Y (a+n+1) 0=readBit Y (a+n+1) := by simp [D,readBit]
    rw [u] at e
    simp only [sum,← Nat.add_assoc] at ih ⊢
    omega

/-- Holds even after rejection. -/
theorem exactNet {Y a n w : Nat} (nz : Y≠0) (lo : Y.log2+1<a)
    (wide : Y.log2+a+n+1<2*w) :
    net Y a n w + 2*interiorMass Y (a+n) w + b (carry Y (a+n) 9) + holes Y a n =
    n + 2*interiorMass Y a w + b (carry Y a 9) := by
  have p := balance nz lo wide
  have q := prefixCount nz lo n
  unfold net interiorMass
  omega

/-- A single missing unit, at any eligible window length, rejects the seed. -/
theorem single {Y a n w : Nat} (nz : Y≠0) (lo : Y.log2+1<a) (l : 9≤a)
    (wide : Y.log2+a+n+1<2*w)
    (short : net Y a n w + 2*interiorMass Y (a+n) w + b (carry Y (a+n) 9) <
      n + 2*interiorMass Y a w + b (carry Y a 9)) :
    ¬SurvivesTo Y (a+n+1) := by
  intro live
  have p := exactNet nz lo wide
  rw [zeroHoles live nz lo l (by omega : a+n<a+n+1)] at p
  omega
#print axioms exactNet
#print axioms single
end DiagonalLedger
