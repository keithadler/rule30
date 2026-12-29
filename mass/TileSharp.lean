import TileShort
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier Repeat84 MixedClock
namespace CountLift.Header.Spatial.Tiles
set_option maxHeartbeats 30000000
set_option maxRecDepth 50000

def avoid (r : Nat) : Nat → Nat → Bool
  | 0,_ => true
  | n+1,x => decide ((x >>> r)%1024 ≠ 0x237) && avoid r n (next x%2^(r+10))

theorem skip {r i n j : Nat} (h : avoid r n (cycleAt r i)=true) (lt : j<n) :
    (cycleAt r (i+j) >>> r)%1024≠0x237 := by
  induction j generalizing i n with
  | zero =>
    cases n with
    | zero => omega
    | succ n => simp only [avoid,Bool.and_eq_true,decide_eq_true_eq] at h;exact h.1
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [show i+(j+1)=i+1+j by omega]
      simp only [avoid,Bool.and_eq_true] at h;exact ih (i:=i+1) (n:=n) h.2 (by omega)

theorem absent {r : Nat} (lt : r<84) (six : r%6=0) (pos : 0<r) :
    avoid r 32 (cycleAt r 1)=true := by
  have c6 : avoid 6 32 (cycleAt 6 1)=true := by decide +kernel
  have c12 : avoid 12 32 (cycleAt 12 1)=true := by decide +kernel
  have c18 : avoid 18 32 (cycleAt 18 1)=true := by decide +kernel
  have c24 : avoid 24 32 (cycleAt 24 1)=true := by decide +kernel
  have c30 : avoid 30 32 (cycleAt 30 1)=true := by decide +kernel
  have c36 : avoid 36 32 (cycleAt 36 1)=true := by decide +kernel
  have c42 : avoid 42 32 (cycleAt 42 1)=true := by decide +kernel
  have c48 : avoid 48 32 (cycleAt 48 1)=true := by decide +kernel
  have c54 : avoid 54 32 (cycleAt 54 1)=true := by decide +kernel
  have c60 : avoid 60 32 (cycleAt 60 1)=true := by decide +kernel
  have c66 : avoid 66 32 (cycleAt 66 1)=true := by decide +kernel
  have c72 : avoid 72 32 (cycleAt 72 1)=true := by decide +kernel
  have c78 : avoid 78 32 (cycleAt 78 1)=true := by decide +kernel
  rcases (show r=6 ∨ r=12 ∨ r=18 ∨ r=24 ∨ r=30 ∨ r=36 ∨ r=42 ∨ r=48 ∨ r=54 ∨ r=60 ∨ r=66 ∨ r=72 ∨ r=78 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

theorem marker {k : Nat} (six : k%6=0) : expected k=0x237 ↔ k%2688=84 := by
  unfold expected word phase
  constructor
  · intro h
    by_cases pos : 0<k%84
    · have a := absent (r:=k%84) (by omega) (by omega) pos
      have bad := skip (j:=31-(k/84+31)%32) a (by omega)
      rw [show 1+(31-(k/84+31)%32)=32-(k/84+31)%32 by omega] at bad
      contradiction
    by_cases b : (k/84+31)%32=0
    · omega
    have a : avoid 0 31 (cycleAt 0 1)=true := by decide +kernel
    have bad := skip (j:=31-(k/84+31)%32) a (by omega)
    rw [show 1+(31-(k/84+31)%32)=32-(k/84+31)%32 by omega] at bad
    rw [show k%84=0 by omega] at h
    contradiction
  intro h
  rw [show k%84=0 by omega,show (k/84+31)%32=0 by omega]
  exact (show (cycleAt 0 32 >>> 0)%1024=0x237 by rw [show 32=32+0 by rfl,lap (by decide) (by decide)];rfl)

theorem minimal {p : Nat} (six : p%6=0)
    (per : ∀ k, 6≤k → k%6=0 → expected (k+p)=expected k) : 2688 ∣ p := by
  have e := per 84 (by decide) (by decide)
  have a := (marker (k:=84+p) (by omega)).mp (e.trans ((marker (by decide : 84%6=0)).mpr rfl))
  omega
#print axioms marker
#print axioms minimal
end CountLift.Header.Spatial.Tiles
