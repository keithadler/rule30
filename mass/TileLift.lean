import TileTest
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier Repeat84 MixedClock
namespace CountLift.Header.Spatial.Tiles
open WaveReturn
set_option maxHeartbeats 3000000

private theorem extendBit {x y k : Nat} (h : x%2^k=y%2^k) (e : x.testBit k=y.testBit k) :
    x%2^(k+1)=y%2^(k+1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases lt : j<k
  · have z := congrArg (fun a : Nat => a.testBit j) h
    simp only [Nat.testBit_mod_two_pow,decide_eq_true lt,Bool.true_and] at z
    rw [z]
  by_cases eq : j=k
  · subst j; rw [e]
  simp [show ¬j<k+1 by omega]

/-- The bit-lifting argument of WaveReturn.period, starting from an already
certified return at a positive depth. -/
theorem lift {x k p : Nat} (h : iter next p x%2^k=x%2^k) (d : Nat) :
    iter next (p*2^d) x%2^(k+d)=x%2^(k+d) := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    let n := p*2^d
    let y := iter next n x
    have e : y%2^(k+d)=x%2^(k+d) := ih
    rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_two,WaveReturn.add,← Nat.add_assoc]
    change iter next n y%2^(k+d+1)=x%2^(k+d+1)
    by_cases b : y.testBit (k+d)=x.testBit (k+d)
    · have eq := extendBit e b
      exact (runCongr eq n).trans eq
    have s := runSplit ⟨e,b⟩ n
    change SplitAt (iter next n y) y (k+d) at s
    exact extendBit (s.1.trans e)
      ((show ∀ a b c : Bool, a≠b → b≠c → a=c by decide) _ _ _ s.2 b)

theorem fold {x k p : Nat} (h : iter next p x%2^k=x%2^k) (m : Nat) :
    iter next m x%2^k=iter next (m%p) x%2^k := by
  have mul (n : Nat) : iter next (p*n) x%2^k=x%2^k := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.mul_succ,WaveReturn.add]
      exact (runCongr ih p).trans h
  conv => lhs; rw [← Nat.div_add_mod m p,WaveReturn.add]
  exact runCongr (mul _) _

theorem cycle32 {x r m : Nat} (lt : r<84) (six : r%6=0)
    (a : x%2^(r+10)=phase r m%2^(r+10)) :
    iter next 32 x%2^(r+10)=x%2^(r+10) := by
  rw [runCongr a 32,a,phase,orbitEq,Nat.add_comm _ 32,lap lt six]

def upper (Y m : Nat) := Y >>> (84*(m+1))

theorem decompose {Y r m : Nat} (e : departure Y=84*(m+1)+r) :
    Y=rep wave (m+1) (upper Y m) := by
  apply WaveReturn.identify (by omega)
  intro i hi
  exact (agrees Y (departure Y)).mp (scan_spec Y _).2.1 i (by omega)

theorem code {Y r m : Nat} (lt : r<84) (e : departure Y=84*(m+1)+r)
    (ok : passes Y) : upper Y m%2^(r+10)=phase r m%2^(r+10) := by
  obtain ⟨_,s,a⟩ := ok
  rw [e] at s a
  have enc := encode lt (by omega) m
  rw [show 84*(m+1)+r-6=84*m+(78+r) by omega,← enc,
    show 84*m+(78+r)+16=84*(m+1)+r+10 by omega] at a
  have g := congrArg (fun u : Nat => u / 2^(84*(m+1))) a
  simp only [Nat.add_assoc,Nat.pow_add,Nat.mod_mul_right_div_self] at g
  have high : rep wave (m+1) (phase r m) >>> (84*(m+1))=phase r m := by
    simpa using WaveReturn.high (m+1) (phase r m) 0
  rw [← Nat.shiftRight_eq_div_pow,← Nat.shiftRight_eq_div_pow,high] at g
  rw [Nat.pow_add]
  exact g

/-- Discard the long wave before computing the next row. Only r+10+d
bits of the upper part are needed for the low 6+d bits of the jump. -/
def reduceRow (x r m d : Nat) :=
  rep wave 1 (iter next (m%(32*2^d)) (x%2^(r+10+d)))

theorem reduced {Y r m : Nat} (lt : r<84) (e : departure Y=84*(m+1)+r)
    (ok : passes Y) (d : Nat) :
    iter F (84*m) Y%2^(84+(r+10+d))=reduceRow (upper Y m) r m d%2^(84+(r+10+d)) := by
  have s := ok.2.1
  have a := lift (cycle32 lt (by omega) (code lt e ok)) d
  conv => lhs; rw [decompose e,WaveReturn.evolve]
  apply rep_congr wave _ _ 1 (r+10+d)
  rw [fold a m]
  exact runCongr (Nat.mod_mod _ _).symm _

theorem jump_low {Y r m : Nat} (lt : r<84) (e : departure Y=84*(m+1)+r)
    (ok : passes Y) (d : Nat) :
    jump Y%2^(6+d)=iter F (84+r+4) (reduceRow (upper Y m) r m d)%2^(6+d) := by
  unfold jump
  rw [e,show 84*(m+1)+r+4=84*m+(84+r+4) by omega,iter_F_add]
  apply localF
  rw [show 6+d+(84+r+4)=84+(r+10+d) by omega]
  exact reduced lt e ok d

theorem future {Y r m : Nat} (lt : r<84) (e : departure Y=84*(m+1)+r)
    (ok : passes Y) (d : Nat) :
    SurvivesTo Y (departure Y+10+d) ↔
      SurvivesTo (reduceRow (upper Y m) r m d) (84+(r+10+d)) := by
  have h := reduced lt e ok d
  rw [e,show 84*(m+1)+r+10+d=84*m+(84+(r+10+d)) by omega]
  conv => lhs; rw [decompose e,WaveReturn.strip]
  conv at h => lhs; rw [decompose e,WaveReturn.evolve]
  rw [← survivesTo_mod_pow2,h,survivesTo_mod_pow2]

#print axioms jump_low
#print axioms future
end CountLift.Header.Spatial.Tiles
