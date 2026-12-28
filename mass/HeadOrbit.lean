import RepeatClock
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins Frame80 MassFrontier Repeat84
namespace HeadOrbit
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2048
def start (x : Nat) := iterR 74 (rep tile 2 x)
def full (m x : Nat) := join 934 base (rep tile (m+2) x)

theorem shiftFull (m u : Nat) :
    iter F 74 (full m u) = rep wave (m+12) (start u) := by
  have small : full m u % 2^(1008+74) = seed 0 0 % 2^(1008+74) := by
    change join 934 base (join 84 tile (join 84 tile (rep tile m u))) % _ =
      join 934 base (join 84 tile (join 84 tile (tile%2^0))) % _
    rw [compose,compose,compose,compose]; apply clip; omega
  have low := localF (n:=1008) (t:=74) small
  have hi := iter_F_shiftRight (full m u) 934 74
  rw [full,drop _ _ _ (by decide : base < 2^934),
    stream (by decide : tile<2^84) (by decide : 74≤84) (by decide +kernel)] at hi
  change iter F 74 (full m u) >>> 1008 = rep wave m (start u) at hi
  conv => lhs; rw [split (iter F 74 (full m u)) 1008,low,hi]
  have fix (x : Nat) : join 1008 (iter F 74 (seed 0 0) % 2^1008) x = rep wave 12 x := by
    simp only [rep]
    repeat rw [compose]
    exact congrArg (fun a => join 1008 a x) (by decide +kernel)
  rw [fix]
  rfl


theorem startFull (m u n : Nat) (pos : 0<n) :
    SurvivesTo (full m u) (74+n) ↔ SurvivesTo (rep wave (m+12) (start u)) n := by
  have eq : full m u%2^74 = base%2^74 := by
    rw [full,← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 74≤934)),crop,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 74≤934))]
  apply tail_swap eq _ (shiftFull m u) _ n pos
  · intro w; rfl
  · rw [rep,join,Nat.testBit_zero,Nat.add_mod,Nat.mul_mod]; simp [wave]



def tip (r h : Nat) := join r (tile%2^r) h
def closed (r h d : Nat) (s : List Nat) : Bool :=
  let b := 20+r+d
  decide (d≤19) && decide (start (tip r h) % 2^b ∈ s) && s.all (fun z =>
    !(accept (trace (rep wave 1 z) (84+b))) && decide (next z % 2^b ∈ s))

theorem orbit {r h d : Nat} {s : List Nat} (cert : closed r h d s = true)
    (m x : Nat) (hx : x%2^(20+r+d) ∈ s) :
    ¬ SurvivesTo (rep wave (m+1) x) (84*(m+1)+(20+r+d)) := by
  simp only [closed,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at cert
  induction m generalizing x with
  | zero =>
    have bad := (cert.2 _ hx).1
    have e := join_congr wave x (x%2^(20+r+d)) 84 (20+r+d) (by rw [Nat.mod_mod])
    change ¬SurvivesTo (join 84 wave x) (84+(20+r+d))
    rw [← survivesTo_mod_pow2,e,survivesTo_mod_pow2]
    simp only [Bool.not_eq_true'] at bad
    exact fun a => Bool.false_ne_true (bad.symm.trans a)
  | succ m ih =>
    have c := (cert.2 _ hx).2
    rw [← next_congr (by rw [Nat.mod_mod] : x % 2^(20+r+d) =
      x%2^(20+r+d)%2^(20+r+d))] at c
    rw [show 84*(m+1+1)+(20+r+d) = 84+(84*(m+1)+(20+r+d)) by omega,
        step_ok _ _ _ (by omega)]
    exact ih _ c

def Kill (r h : Nat) := ∀ m, ¬ SurvivesTo (full m (tip r h)) (1102+84*m+r+19)
theorem kill {r h d : Nat} {s : List Nat} (cert : closed r h d s = true) : Kill r h := by
  have e := cert
  simp only [closed,Bool.and_eq_true,decide_eq_true_eq] at e
  intro m live
  apply orbit cert (m+11) _ e.1.2
  rw [← startFull _ _ _ (by omega)]
  exact survivesTo_mono (by have := e.1.1; omega) live
end HeadOrbit
