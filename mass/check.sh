#!/bin/sh
# Run against an existing checkout of the official PrizeKit.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
cd "${1:?Pass the path to Rule30PrizeKit}/lean"
pin=d21a0ec7e678d5018ce13e6acfb89831801dac7b
if [ "$(git rev-parse HEAD)" != "$pin" ]; then
  echo "Warning: tested against $pin, checking the supplied revision instead." >&2
fi
lake build Ruliology.CellularAutomata.Rule30ZeroCoastBridge Ruliology.CellularAutomata.Rule30PackedReconstruction Ruliology.CellularAutomata.Rule30ConeTip Ruliology.CellularAutomata.Rule30LateTwins
obj=$(mktemp -d)
modules="Leader MassFrontier Rescue Plateau EarlyExit Exact Drop ForcedGrowth TwoBits RepairTransfer Parity Returns Adjacent SwitchRepair HeadBand Band500 History History44 ForcedSwitch Residues Deadlines Triple Delay220 Delay223 Pressure Meetings Cut124 CutProof MeetingCap Predictions EvenCap FiniteTransfer OriginWindow OriginCascade OriginLeader OneOrigin EarlyProbe LeaderLoad FinitePressure SplitScale SampleCap SampleTest Odd34 Edge1100 History100 Odd80 OddDescent Band1200 Outer100 Frame80 FramePhase PhaseCounts FrameCut FrameTests PhaseTransfer PhaseCover BandRewind PhaseRetreat PhaseDeep PhaseBounds PhaseStep PhaseLinks PhaseResidual PhaseBatch PhaseInduction PhaseWitness PhasePull PhasePropagation PhaseOrigins PhaseCone PhaseUnmatched Repeat84 RepeatCheck RepeatClock RepeatDeadline SharpSix ShortRun ResetDeadline MixedClock GapPairs EarlyMixed ParallelTrace PackedCover PackedRange PackedSharp HeadOrbit HeadBoundary HeadCases HeadDispatch HeadSharp HeadSmall HeadUniform MixedTriple HeadSwitch CombinedFrontier DirectedTriple FourTriples Screen264 Frontier265 ResetFork GapMemory GapSpatial ResetMachine ForkRewind ForkCriterion ForkChain ForkScreen GapPowers ResetPowers GapExpansion MixedSchedule MixedFrontier SparseChain ChainBand ChainCut ReverseCut FreePrefix ChainLift ChainWords ChainFan ChainPrefix ChainRange ChainSquare SquareScreen FiniteRun FiniteOrbit FiniteChain ChainBarrier ChainSlope OrbitScreen HeadEntry EntryProof Sharp272 Screen272 Frontier273 ResetCount ResetFiber ResetSaturation ShortChain ShortPropagation FullScreen FullBarrier MissingHistory EndpointBand EndpointPhase EndpointLift EndpointTotal EndpointTest PairRoutes PairTest PairFloor PairCount PairCut WaveReturn WaveTransfer WaveProbeTransfer TailWindow JointPair SparseTails LateTails GrowingCover BlockEscape BlockCriterion MovingProbe RepeatAudit"
cleanup() {
  for name in $modules; do
    rm -f "$obj/$name.olean"
  done
  rmdir "$obj"
}
trap cleanup EXIT
export LEAN_PATH="$obj${LEAN_PATH:+:$LEAN_PATH}"
for name in $modules; do
  lake env lean -R "$here" -o "$obj/$name.olean" "$here/$name.lean"
done
for name in Density Examples; do
  lake env lean "$here/$name.lean"
done
