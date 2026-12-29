#!/bin/sh
# Run against an existing checkout of the official PrizeKit.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
cd "${1:?Pass the path to Rule30PrizeKit}/lean"
pin=d21a0ec7e678d5018ce13e6acfb89831801dac7b
if [ "$(git rev-parse HEAD)" != "$pin" ]; then
  echo "Warning: tested against $pin, checking the supplied revision instead." >&2
fi
lake build Ruliology.CellularAutomata.Rule30ZeroCoastBridge Ruliology.CellularAutomata.Rule30PackedReconstruction Ruliology.CellularAutomata.Rule30ConeTip Ruliology.CellularAutomata.Rule30LateTwins Ruliology.CellularAutomata.Rule30MaskedPacking Ruliology.CellularAutomata.Rule30NineTenthsRing Ruliology.CellularAutomata.Rule30PeriodicThreeFive
obj=$(mktemp -d)
modules="Leader MassFrontier Rescue Plateau EarlyExit Exact Drop ForcedGrowth TwoBits RepairTransfer Parity Returns Adjacent SwitchRepair HeadBand Band500 History History44 ForcedSwitch Residues Deadlines Triple Delay220 Delay223 Pressure Meetings Cut124 CutProof MeetingCap Predictions EvenCap FiniteTransfer OriginWindow OriginCascade OriginLeader OneOrigin EarlyProbe LeaderLoad FinitePressure SplitScale SampleCap SampleTest Odd34 Edge1100 History100 Odd80 OddDescent Band1200 Outer100 Frame80 FramePhase PhaseCounts FrameCut FrameTests PhaseTransfer PhaseCover BandRewind PhaseRetreat PhaseDeep PhaseBounds PhaseStep PhaseLinks PhaseResidual PhaseBatch PhaseInduction PhaseWitness ParallelTrace PackedCover PackedRange PackedSharp Repeat84 RepeatClock HeadOrbit HeadBoundary HeadCases HeadDispatch HeadSharp HeadSmall HeadUniform MixedClock GapPairs EarlyMixed MixedTriple HeadSwitch CombinedFrontier DirectedTriple FourTriples Screen264 Frontier265 ResetFork GapMemory GapSpatial ResetMachine ForkRewind ForkCriterion ForkChain ForkScreen GapPowers ResetPowers GapExpansion MixedSchedule MixedFrontier SparseChain ChainBand ChainCut ReverseCut ChainLift ChainWords ChainFan ChainPrefix ChainRange ChainSquare SquareScreen FiniteRun FiniteOrbit FiniteChain ChainBarrier ChainSlope OrbitScreen ResetCount ResetFiber ResetSaturation ShortChain ShortPropagation FullScreen FullBarrier MissingHistory EndpointBand EndpointPhase EndpointLift EndpointTotal EndpointTest PairRoutes PairTest PairCount PairFloor WaveReturn WaveTransfer WaveCycle WaveCases WaveEndpoint WaveRange WaveMixed WaveFrontier PairCut WaveProbeTransfer FirstTenBand FirstTen TenTiles TenReduce TenSearch TenSuffix TenMixed TenFrontier TenCases TenUniform TenSharp SecondBand SecondTen PairedTiles PairedSearch PairedSuffix PairedDeadline PairedSharp PairedFull ThirdBand JointThird JointSix FreeEndpoint EndpointFreedom JointBarrier SixRows SixMerge SixFloor FifthGap FifthFloor MixedAudit FifthBand FixedFifth ResetDeadline BoundedTens ClockMismatch BandMarker OrbitGate GateHistory PiecewiseClock ThreeStates GateSearch AfterFifth LateWindow ContinuationCheck ContinuationAudit MarkerBand MarkerLift MarkerCheck MarkerFloor BalancedFactors BranchSpacing CodedBalance UnbalancedGaps GapPalindrome MixedBalance BalanceAudit SharedPair SharedPairFloor PairSpacing FactorGrowth FactorReturns FactorBound GapComplexity DensitySwing PairedBlocks SparseOrders MixedGrowth GrowthAudit PackingCredit SplitTable GapChain GapAlign GapSplit GapCost WordCharge WordNodes WeightedPacking DenseOnly AbstractGaps Coexist FiniteGaps CountLift CountGroups CountArithmetic CountContradiction CountFloor CountProduct CountParity CountBasin CountBudget CountAudit BasinTree BasinSize BasinGrowth VariableCap BasinCut HorizonOrbit FiniteBasin SavingFloor Earlier BasinCap BasinAdvance BasinSharp BasinWindow SharpFloor SharpReset OuterBand OuterProgress OuterTest OuterFloor OuterBits LongBand LongOrbit EveryReset SaturatedFork SingleReset LongFloor MissingSuffix LowReset OuterWave OuterLate OuterResidual OuterWindow HeaderDeadline ThirdGap SparseHeader OuterSlide OuterExtended MixedBand MixedOrbit DeepPrefix TenthGap TenthFloor HeaderSpatial HeaderChain HeaderPath HeaderUniform HeaderScan HeaderStop BandMask ShiftSeparation LagEvents LagDrift GapForecast GapScreen GapSignature GapOrbit HeaderCycles HeaderBarrier HeaderTrigger HeaderPair EdgeStart EdgeWitness HeaderEnd TileCode TileReturn TileTest TileLift TileShort TileSharp WavePullback WaveAge WaveDeadline WaveGeneral InteriorShadow InteriorOrbit InteriorRate InteriorCode InteriorGrowth InteriorLimit InteriorStop TenFilm TenRewind TenStretch TenChanges TenBudget InteriorRuns BurstBound BurstWalk DoublingTens DoublingMix BurstFailure TenCorner TenMargin TenSlack TenInterior TenCumulative TenRatio AltFilm AltLap AltSlope AltWindow AltGaps AltTable AltMixed AltCharge AltSparse DiagonalLedger DiagonalExcess AltDiagonal AltFlux DeepFlux AltFrequency DeepRate DeepMass DeepChain DeepFailure DeepHoles DeepWitness DeepBlock DeepCut DeepTarget DeepReset ResetDecode ResetPartner PartnerFast PartnerLift PartnerBlocks PartnerTarget PartnerWindow WhiteDynamics WhiteTree WhiteBound WhiteLimit WhiteScore WhiteCover WhiteRare WhiteFrontier"
cleanup() {
  for name in $modules; do
    rm -f "$obj/$name.olean"
  done
  rmdir "$obj"
}
trap cleanup EXIT
export LEAN_PATH="$obj${LEAN_PATH:+:$LEAN_PATH}"
for name in $modules; do
  case "$name" in
    TenFilm|TenRewind|TenCorner) set -- -j 1 -M 3800 -DElab.async=false ;;
    HeaderCycles) set -- -j 4 -M 1800 ;;
    WaveCases|WaveRange|PairCut|TenCases|PairedSuffix|ThirdBand|FifthBand|GateSearch|MarkerBand) set -- -j2 ;;
    *) set -- ;;
  esac
  lake env lean "$@" -R "$here" -o "$obj/$name.olean" "$here/$name.lean"
done
for name in Density Examples; do
  lake env lean "$here/$name.lean"
done
