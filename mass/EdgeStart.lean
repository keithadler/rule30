import WaveCycle
import MarkerBand
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open Rule30LateTwins MassFrontier Repeat84 WaveReturn
namespace CountLift.Header.Edge
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 8192
def mark := MarkerBand.band[4]!
def baseRow := cap 76 mark
def result := 20686198399387772525436825878

theorem back : iter next 12 result%2^95=baseRow%2^95 := by decide +kernel

theorem residue : iter next (2^95-12) baseRow%2^95=result%2^95 := by
  have eq := runCongr back (2^95-12)
  rw [← WaveReturn.add,show 12+(2^95-12)=2^95 by decide,WaveReturn.period] at eq
  exact eq.symm

theorem last : SurvivesTo (rep wave 1 result) (84+95) := by decide +kernel
#print axioms residue
end CountLift.Header.Edge
