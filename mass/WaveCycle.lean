import WaveTransfer
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Endpoint Repeat84
namespace WaveReturn
set_option maxHeartbeats 3000000
def scan (k : Nat) : Nat → Nat → Nat × Bool
  | 0, x => (x,true)
  | n+1, x =>
    let a := scan k n (next x % 2^k)
    (a.1, !(accept (trace (rep wave 1 x) (84+k))) && a.2)

theorem stitch {k x y z a b : Nat} (u : scan k a x=(y,true))
    (v : scan k b y=(z,true)) : scan k (a+b) x=(z,true) := by
  induction a generalizing x with
  | zero =>
    change (x,true)=(y,true) at u
    rwa [Nat.zero_add,(Prod.mk.inj u).1]
  | succ a ih =>
    simp only [scan,Prod.mk.injEq,Bool.and_eq_true] at u
    have r := ih (x:=next x%2^k) (Prod.ext u.1 u.2.2)
    rw [Nat.succ_add,scan,r,u.2.1]
    rfl

def path (k : Nat) : Nat → List Nat → Nat → Bool
  | x, [], y => decide (x=y)
  | x, a::as, y => decide (scan k 1 x=(a,true)) && path k a as y

theorem byPath {k x y : Nat} {as : List Nat} (ok : path k x as y=true) :
    scan k as.length x=(y,true) := by
  induction as generalizing x with
  | nil =>
    simp only [path,decide_eq_true_eq] at ok
    subst x; rfl
  | cons a as ih =>
    simp only [path,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [List.length_cons,Nat.add_comm]
    exact stitch ok.1 (ih ok.2)

-- Keep the evaluator from unfolding long scans while joining proofs.
structure Checked (k n x y : Nat) : Prop where
  valid : scan k n x=(y,true)

theorem chunk {k x y : Nat} {as : List Nat} (ok : path k x as y=true) :
    Checked k as.length x y := ⟨byPath ok⟩

theorem link {k x y z a b : Nat} (u : Checked k a x y)
    (v : Checked k b y z) : Checked k (a+b) x z := ⟨stitch u.valid v.valid⟩

theorem segment {n k x : Nat} (ok : (scan k n x).2=true) (y : Nat) (eq : y%2^k=x) :
    (iter next n y)%2^k=(scan k n x).1 ∧
    ∀ j, j<n → ¬SurvivesTo (rep wave 1 (iter next j y)) (84+k) := by
  induction n generalizing x y with
  | zero => exact ⟨eq,by intro j e;omega⟩
  | succ n ih =>
    simp only [scan,Bool.and_eq_true,Bool.not_eq_true'] at ok
    have low : y%2^k=x%2^k := by rw [← eq,Nat.mod_mod]
    obtain ⟨e,dead⟩ := ih ok.2 (next y) (next_congr low)
    have inc (m : Nat) : iter next (m+1) y=iter next m (next y) := by
      rw [Nat.add_comm,add];rfl
    refine ⟨by rw [inc]; exact e,?_⟩
    intro j lt
    cases j with
    | zero =>
      have a : rep wave 1 y%2^(84+k)=rep wave 1 x%2^(84+k) := rep_congr _ _ _ 1 _ low
      change ¬SurvivesTo (rep wave 1 y) (84+k)
      rw [← survivesTo_mod_pow2,a,survivesTo_mod_pow2]
      exact fun s => Bool.false_ne_true (ok.1.symm.trans s)
    | succ j => rw [inc];exact dead _ (by omega)

def safeCycle (k n x : Nat) := decide (0<n) && decide (scan k n (x%2^k)=(x%2^k,true))

theorem finish {k n x y : Nat} (pos : 0<n) (start : x%2^k=y)
    (test : scan k n y=(y,true)) : safeCycle k n x=true := by
  simp [safeCycle,pos,start,test]

theorem close {k n x y : Nat} (pos : 0<n) (start : x%2^k=y)
    (test : Checked k n y y) : safeCycle k n x=true := finish pos start test.valid

theorem kills {k n x : Nat} (ok : safeCycle k n x=true) (m : Nat) :
    ¬SurvivesTo (rep wave (m+1) x) (84*m+(84+k)) := by
  simp only [safeCycle,Bool.and_eq_true,decide_eq_true_eq] at ok
  rw [strip]
  have all (j y : Nat) (e : y%2^k=x%2^k) :
      ¬SurvivesTo (rep wave 1 (iter next j y)) (84+k) := by
    induction j using Nat.strongRecOn generalizing y with
    | ind j ih =>
      obtain ⟨eq,dead⟩ := segment (n:=n) (by rw [ok.2]) y e
      by_cases small : j<n
      · exact dead _ small
      rw [show j=n+(j-n) by omega,add]
      exact ih (j-n) (by omega) _ (by rwa [ok.2] at eq)
  exact all m x rfl

def cap (r b : Nat) := join r (wave%2^r) b
def Stop (r b : Nat) := ∀ m,
    ¬SurvivesTo (rep wave (m+1) (cap r b)) (84*(m+1)+r+20)

theorem stop {r b d n : Nat} (le : d≤20)
    (ok : safeCycle (r+d) n (cap r b)=true) : Stop r b := by
  intro m live
  exact kills ok m (survivesTo_mono (by omega) live)

#print axioms stop
end WaveReturn
