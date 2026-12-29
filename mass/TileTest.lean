import TileReturn
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier Repeat84 MixedClock
namespace CountLift.Header.Spatial.Tiles

theorem low {r : Nat} (lt : r<84) (n : Nat) :
    cycleAt r n%2^r=wave%2^r := by
  induction n with
  | zero => rw [cycleAt,baseRow,crop,Nat.mod_mod]
  | succ n ih =>
    have fixed : next wave%2^84=wave%2^84 := by decide +kernel
    have d := Nat.pow_dvd_pow 2 (show r≤84 by omega)
    rw [cycleAt,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (show r≤r+10 by omega)),
      next_congr ih,← Nat.mod_mod_of_dvd (next wave) d,fixed,Nat.mod_mod_of_dvd _ d]

theorem parts (x y k : Nat) :
    x%2^(k+10)=y%2^(k+10) ↔
      x%2^k=y%2^k ∧ (x >>> k)%1024=(y >>> k)%1024 := by
  have d := Nat.pow_dvd_pow 2 (show k≤k+10 by omega)
  have splitEq (u : Nat) : u%2^(k+10)/2^k=(u >>> k)%1024 := by
    rw [Nat.pow_add,Nat.mod_mul_right_div_self,Nat.shiftRight_eq_div_pow]
  rw [← splitEq,← splitEq,← Nat.mod_mod_of_dvd x d,← Nat.mod_mod_of_dvd y d]
  constructor
  · intro e;rw [e];exact ⟨rfl,rfl⟩
  rintro ⟨a,b⟩
  exact (Nat.mod_add_div (x%2^(k+10)) (2^k)).symm.trans
    (by rw [a,b,Nat.mod_add_div])

def word (r m : Nat) := (phase r m >>> r)%1024

theorem test {Y r m : Nat} (lt : r<84) (six : r%6=0)
    (e : departure Y=84*(m+1)+r) :
    passes Y ↔ (Y >>> departure Y)%1024=word r m := by
  let X := rep wave (m+1) (phase r m)
  have pre : Y%2^(84*(m+1)+r)=X%2^(84*(m+1)+r) := by
    have a : Y%2^(84*(m+1)+r)=rep wave (m+2) 0%2^(84*(m+1)+r) := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
      by_cases h : i<84*(m+1)+r
      · rw [(scan_spec Y _).2.1 i (show i<departure Y by omega),tileBit _ _ (by omega : i<84*(m+2))]
      simp [h]
    have same : rep wave (m+2) 0=rep wave (m+1) wave := by
      clear a e X
      induction m with
      | zero => simp [rep,Repeat84.join]
      | succ m ih => exact congrArg (Repeat84.join 84 wave) ih
    rw [a,same]
    exact rep_congr wave _ _ (m+1) r (low lt _).symm
  have sig := encode lt six m
  rw [show 84*m+(78+r)+16=84*(m+1)+r+10 by omega] at sig
  have hi : X >>> (84*(m+1)+r)=phase r m >>> r := WaveReturn.high _ _ _
  change X%_= _ at sig
  unfold passes
  simp only [e,show 84*(m+1)+r-6=84*m+(78+r) by omega,← sig,parts,pre,hi,
    show 6≤84*(m+1)+r by omega,show (84*(m+1)+r)%6=0 by omega,true_and]
  rfl
#print axioms test
end CountLift.Header.Spatial.Tiles
