import GapOrbit
import WaveProbeTransfer
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier Repeat84 MixedClock
namespace CountLift.Header.Spatial.Tiles
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

def codes : List Nat :=
  [0x237,0xdb,0x72,0x006,0x177,0x2d8,0x2fb,0x312,0x298,0x387,0x1b1,0x29c,0x1a3,0x35c]
def baseRow (r : Nat) := Repeat84.join r (wave%2^r) (codes[r/6]!)
def cycleAt (r : Nat) : Nat → Nat
  | 0 => baseRow r
  | n+1 => next (cycleAt r n) % 2^(r+10)

def check (r : Nat) : Bool :=
  let y := rep wave 1 (baseRow r)
  decide (trace y (78+r)=trace (rep wave 2 0) (78+r) ∧
    trace (iter F (78+r) y) 16=block10++block6 ∧
    cycleAt r 32=baseRow r ∧ cycleAt r 16≠baseRow r)

theorem checked {r : Nat} (lt : r<84) (six : r%6=0) : check r=true := by
  have c0 : check 0=true := by decide +kernel
  have c6 : check 6=true := by decide +kernel
  have c12 : check 12=true := by decide +kernel
  have c18 : check 18=true := by decide +kernel
  have c24 : check 24=true := by decide +kernel
  have c30 : check 30=true := by decide +kernel
  have c36 : check 36=true := by decide +kernel
  have c42 : check 42=true := by decide +kernel
  have c48 : check 48=true := by decide +kernel
  have c54 : check 54=true := by decide +kernel
  have c60 : check 60=true := by decide +kernel
  have c66 : check 66=true := by decide +kernel
  have c72 : check 72=true := by decide +kernel
  have c78 : check 78=true := by decide +kernel
  rcases (show r=0 ∨ r=6 ∨ r=12 ∨ r=18 ∨ r=24 ∨ r=30 ∨ r=36 ∨ r=42 ∨ r=48 ∨ r=54 ∨ r=60 ∨ r=66 ∨ r=72 ∨ r=78 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
end CountLift.Header.Spatial.Tiles
