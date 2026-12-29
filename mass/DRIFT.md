# Testing successive ten-step gaps

[Interior departures](INTERIOR.md) gives an exact 448-entry test and a failure bound for sparse mixed histories. Staying below the header eventually holds even without survival. Mass divergence remains open.

**Mass divergence remains open.** The results below apply to mixed histories in the one-sided B35 model. They constrain every successive ten-step gap, even when the spacing changes indefinitely.

## An exact test at each departure

Start at a reset and number the row bits from zero, low bit first. Let k be the first bit where the row differs from the repeating [84-bit wave](Repeat84.lean) for six-step gaps. [GapSignature.local_iff](GapSignature.lean) in the namespace `CountLift.Header.Spatial` gives an equivalence for any reset row Y, with no header assumption. Survival for k + 10 observations holds exactly when

- k is a positive multiple of six, and
- Y modulo 2^(k+10) equals `signature (k-6)`.

The signature is the inverse trace of k − 6 ticks of the six-step clock, one ten-step block, then six more observations. The departure fixes bits 0 through k. Of the 512 choices for bits k + 1 through k + 9, **at most one passes**. The proof uses the PrizeKit trace bijection. Successive tests concern different evolved rows. Multiplying their rejection rates would require a separate argument about dependence.

## One stopping condition for all finite reset rows

[GapOrbit](GapOrbit.lean) removes the header assumption from the iteration. Given a finite row at a reset, find the first departure k and apply the test above. If it passes, advance Rule 30 by k + 4 ticks to the reset closing the ten and repeat. A departure always exists because the finite row ends in zeros and the wave keeps repeating.

The theorem `forever` proves that passing every iteration is equivalent to surviving every finite horizon. Each pass certifies the intervening blocks and the new reset. Conversely, an immortal row stays immortal at the closing reset. The PrizeKit reset lemma handles seeds starting away from a reset.

**`orbit_mass_iff` says mass diverges exactly when every finite reset row eventually fails this test.** This is a reformulation. We have no proof that the iteration always stops.

## Failure at the header

The parallel Formalize session verified [all 1,344 phase and offset cases](HEADER-BARRIER.md). If q ≥ 84 bits lie beneath a settled header and the first departure is at or beyond q, the current signature test or the next one must fail. Survival for q + 20 observations is impossible. The bound is sharp across the full header family. [HeaderEnd.necessary](HeaderEnd.lean) shows that after 2,494 jumps, every hypothetical immortal row must always depart strictly below its settled header.

## What the header forces

For the [two selected headers](SINGLE.md#parallel-header-test-and-credit), r + 50 low bits lie below the header. At a reset t the header starts at r + 50 + t. Its first 11 bits suffice to force departure from any phase of the wave. [HeaderSpatial.step](HeaderSpatial.lean) forces the next ten to close by tick r + 64 + 2t if the row survives for r + 65 + 2t observations.

In the [second-ten test](MIXED-TENS.md), [HeaderUniform.more](HeaderUniform.lean) forces n additional tens given survival for

    2^n (2r + 117) − r − 63 observations.

For the third ten this improves 3r + 3,960 to **3r + 171**. These are sufficient observation counts, with no claim of optimality.

[HeaderChain](HeaderChain.lean) and [HeaderPath](HeaderPath.lean) record consecutive tens and verify the intervening sixes. [HeaderScan](HeaderScan.lean) finds each departure directly in the current row and checks the ten. [HeaderStop.walk_mass_iff](HeaderStop.lean) specifies the remaining task. For each allowed tip, header and residue modulo 16, find arbitrarily large indices m and a finite scan length n at each such m for which **every** compatible row with the [102 fixed low bits](DeepPrefix.lean) fails the scan starting at tick 96. The same n must work across that width.

## Predictability limits

[BandMask](BandMask.lean) checks all 16 header phases. None of their low 18-bit strings occurs at a positive offset in any phase, including offsets into zero padding. Seventeen bits can match at offset 2,333. [ShiftSeparation](ShiftSeparation.lean) converts this to a trace comparison. For starts a < b, a difference occurs by offset K + b, with K = r + 67. This saves 5,482 ticks over the general finite-seed bound. The same saving applies to any nonzero seed after age 24,938.

From any reset t, a predictor with p states guesses the next gap length. Its transition after a correct guess is deterministic. After an error it can restart in any state. [GapForecast.errors](GapForecast.lean) forces at least m errors if the row survives for

    2^m (t + K + 20p + 10) − (K + 20p + 10) + 1 observations.

A run of correct guesses repeats a state within p transitions. Continued success would make two shifted gap sequences agree beyond the trace comparison bound. Iterating this argument gives the deadline. [GapScreen.distance](GapScreen.lean) specializes it to differences from any repeating template of period p.

[GapDrift.oscillation](LagDrift.lean) also forces at least m rises and m falls in the number of tens in a sliding window of p consecutive gaps. Its deadline is one plus [reach](LagEvents.lean) with arguments K, t + 10p and p + 2m − 1. [GapDrift.screen](GapScreen.lean) applies both bounds to successful scans. The bounds allow histories with sufficiently frequent prediction errors and oscillations.

## Credit and checks

The parallel Formalize session supplied HeaderSpatial through HeaderStop. This branch adds the signature, orbit, offset, prediction and oscillation proofs. The underlying trace bijection and mass equivalence come from the [PrizeKit B35 bridge](https://github.com/WolframInstitute/Rule30PrizeKit/blob/d21a0ec7e678d5018ce13e6acfb89831801dac7b/lean/Ruliology/CellularAutomata/Rule30ZeroCoastBridge.lean). See [earlier contributions](GROWTH.md#prior-work-and-attribution) for Erica Jen's argument, the B35 bridge authors and related repetition results, and [counting credits](COUNTING.md#credit-and-verification) for prior inverse-history work. Run `sh mass/check.sh /path/to/Rule30PrizeKit` from the repository root.
