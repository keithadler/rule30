import Repeat84
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins Frame80 PhaseStep MassFrontier
namespace Repeat84
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048
set_option maxHeartbeats 3000000

theorem rep_congr (p x y a b : Nat) (e : x%2^b = y%2^b) :
    rep p a x % 2^(84*a+b) = rep p a y % 2^(84*a+b) := by
  induction a with
  | zero => simpa [rep] using e
  | succ a ih =>
    rw [show 84*(a+1)+b=84+(84*a+b) by omega]
    exact join_congr p _ _ _ _ ih

theorem init_low (r : Nat) (hi : r<84) :
    init r % 2^(20+r) = rep wave 2 0 % 2^(20+r) := by
  have e : tile%2^r = rep tile 2 0 % 2^r := by
    symm
    exact clip 84 tile (rep tile 1 0) 0 r (by omega) |>.trans (by simp [join])
  have a := rep_congr tile _ _ 2 r (by rw [Nat.mod_mod,e] :
    tile%2^r%2^r = rep tile 2 0%2^r)
  rw [show 84*2+r=20+r+74+74 by omega] at a
  have b := localR (t:=74) (n:=20+r) a
  have eq : iterR 74 (rep tile 2 (rep tile 2 0)) % 2^104 =
      rep wave 2 0 % 2^104 := by decide +kernel
  have dvd := Nat.pow_dvd_pow 2 (show 20+r ≤ 104 by omega)
  unfold init
  rw [b,← Nat.mod_mod_of_dvd _ dvd,eq,Nat.mod_mod_of_dvd _ dvd]

def clock (i : Nat) := decide (i%6 ≠ 0)

theorem wave84 (i : Nat) (hi : i<84) : readBit wave i = clock i := by
  have c : (List.range 84).all (fun t => readBit wave t == clock t) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp c i (List.mem_range.mpr hi))

theorem read_congr {x y n : Nat} (e : x%2^n=y%2^n) (i : Nat) (hi : i<n) :
    readBit x i = readBit y i := by
  have eq := (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mpr e
  have a := congrArg (fun w : List Bool => w[i]?) eq
  rwa [List.getElem?_eq_getElem (by rw [trace_length]; exact hi),
    List.getElem?_eq_getElem (by rw [trace_length]; exact hi),
    trace_getElem _ _ _ hi,trace_getElem _ _ _ hi,Option.some.injEq] at a

theorem wave_read (a x i : Nat) (hi : i<84*(a+1)) :
    readBit (rep wave (a+1) x) i = clock i := by
  induction a generalizing i x with
  | zero =>
    apply Eq.trans _ (wave84 i (by omega))
    exact read_congr (by rw [rep,crop] : rep wave (0+1) x % 2^84=wave%2^84) i (by omega)
  | succ a ih =>
    by_cases small : i<84
    · apply Eq.trans _ (wave84 i small)
      exact read_congr (by rw [rep,crop] : rep wave (a+1+1) x % 2^84=wave%2^84) i small
    have b := ih (next x) (i-84) (by omega)
    have c : clock (i-84) = clock i := by unfold clock; rw [show (i-84)%6=i%6 by omega]
    unfold readBit
    conv => lhs; rw [show i=84+(i-84) by omega,iter_F_add,step]
    exact b.trans c

theorem clock_read (m r i : Nat) (hi : r<84) (small : i<1102+84*m+r-74) :
    readBit (iter F 74 (seed m r)) i = clock i := by
  rw [tile_shift]
  have a := rep_congr wave _ _ (m+12) (20+r) (init_low r hi)
  apply Eq.trans (read_congr a i (by omega))
  have b (j : Nat) : rep wave j (rep wave 2 0) = rep wave (j+2) 0 := by
    induction j with
    | zero => rfl
    | succ j ih => exact congrArg (join 84 wave) ih
  rw [b]
  exact wave_read (m+13) 0 i (by omega)

theorem low80 (m r : Nat) : seed m r % 2^80 = code := by
  unfold seed
  rw [clip 934 _ _ 0 80 (by decide)]
  decide +kernel

def Pattern (y n : Nat) := y%2^80=code ∧
  ∀ i, i<n-74 → readBit (iter F 74 y) i = clock i

theorem unique_prefix {y m r : Nat} (hi : r<84) (p : Pattern y (1102+84*m+r)) :
    y%2^(1102+84*m+r) = seed m r % 2^(1102+84*m+r) := by
  apply (trace_eq_iff_mod_pow2_eq_and_seedOfTrace_bijection _ _ _ []).1.mp
  apply List.ext_getElem
  · rw [trace_length,trace_length]
  intro i a _
  rw [trace_length] at a
  rw [trace_getElem _ _ _ a,trace_getElem _ _ _ a]
  by_cases e : i<74
  · exact read_congr (p.1.trans (low80 m r).symm) i (by omega)
  rw [show i=74+(i-74) by omega,iter_F_add,iter_F_add]
  exact (p.2 _ (by omega)).trans (clock_read m r _ hi (by omega)).symm
end Repeat84
