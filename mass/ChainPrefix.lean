import ChainFan
open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30ZeroCoastBridge
open MassFrontier Frame80
namespace ChainPrefix
def a := block6++(block6++(block6++(block10++(block6++(block10++(block10++block6))))))
def b := block10++(block10++(block6++(block10++(block10++block6))))
def c := block6++(block6++(block6++(block10++(block10++block6))))
def d := block10++(block10++(block10++block6))
def word := trace code 74 ++ a
def start := word ++ [false]
set_option maxRecDepth 20000
theorem size : word.length=134 := by decide +kernel
end ChainPrefix
