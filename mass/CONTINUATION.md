# After the fifth ten-step gap

**Mass divergence remains open.** The common continuation can be tested using one fixed 4860-bit prefix per tip and three clock states. Lean proves failure at unbounded widths for continuations that follow the six-step clock long enough. A survivor that switches earlier can still pass this argument.

## Where the branches meet

Starting with the [six histories](MIXED.md), append one of three lists of reset gaps at tick 208.

| Gaps | Fifth ten starts | Sixth ten starts | Common endpoint |
| --- | ---: | ---: | ---: |
| 10, 10, 6, 6 | 208 | 218 | 240 |
| 10, 6, 10, 6 | 208 | 224 | 240 |
| 10, 6, 6, 10 | 208 | 230 | 240 |

[FixedFifth](FixedFifth.lean) constructs all 18 histories with the same endpoint V under the hypothesis of an immortal finite seed, at suitable late times. This is an inverse construction. The original seed need not follow any of the 18 histories.

Write Z for the row 24 ticks after V. For either tip b, the condition called Gate is simply that dropping the low r bits of Z gives the explicit marker for b. For r ≥ 264, [OrbitGate](OrbitGate.lean) recovers all 18 predecessor histories from this condition alone. Checking them again cannot narrow the search. In fact [GateHistory](GateHistory.lean) proves that each observation word of length 24 + r occurs for exactly one V satisfying Gate, including every legal word.

## An exact finite test

[ThreeStates](ThreeStates.lean) proves that excluding every such V by time 24 + H is equivalent to excluding every Z with that marker for H observations from ages 0, 1 and 2. Every continuation accepted from age 3 is already accepted from age 1.

[ContinuationCheck](ContinuationCheck.lean) enumerates the legal r-bit words for each age, reconstructs the low bits, attaches the marker and checks r + H observations. Its parameter H counts **extra** observations. The theorem `check_iff` says that mass divergence holds exactly when, for each tip and each residue modulo 16, arbitrarily large r in that residue admit some finite H with `reject r b H = true`. This specification still has exponentially many legal prefixes. It does not supply a uniform certificate.

## What fails at unbounded widths

Set S = 84 × (2⁸⁸m + 1) for a natural number m.

* [AfterFifth](AfterFifth.lean) proves that for S + 47 ≤ r ≤ S + 70, a row in any of the 16 phases following the six-step clock for S observations fails by S + 88, even with a freely chosen legal suffix. At r = S + 70 and m ≥ 1, one tip admits examples surviving from V through 24 + S + 87 and failing one observation later.
* [LateWindow](LateWindow.lean) allows any earlier history. For an even offset A with S + 47 ≤ r + A ≤ S + 62, survival from V through 24 + A + S + 96 forces a ten-step gap starting at j with 24 + A ≤ j and j + 6 < 32 + A + S. The closing reset is verified. Such offsets exist arbitrarily late for each fixed r.
* [BoundedTens](BoundedTens.lean) also gives a finite deadline from the earlier six-history endpoint U. With at most n completed tens through (2ⁿ⁺¹ − 1)(q + 465), survival to that horizon is impossible. Here q counts the free bits below the original 1935-bit head.
* [BandMarker](BandMarker.lean) distinguishes band rows with at most s free bits in s + 19 observations. The bound is sharp for general band rows. [PiecewiseClock](PiecewiseClock.lean) uses this to rule out k consecutive periodic pieces of periods at most P covering the first (2ᵏ − 1)(r + 2P + 18) + 1 observations of Z.

## Remaining proof obligation

In `remaining_iff`, take S = 84 × (2⁸⁸(m + 1) + 1) and r = S + 47 + ((p + 13) mod 16). For each tip and residue p, it suffices to find arbitrarily large m and a finite horizon eliminating all Gate rows V with a completed ten starting at j ≥ 24 and j + 6 < 32 + S. The window theorem forces this gap. It gives no contradiction when the gap occurs. Excluding these mixed histories is the missing step.

## Verification and credit

This work builds on the official [ZeroCoastBridge](https://github.com/WolframInstitute/Rule30PrizeKit/blob/d21a0ec7e678d5018ce13e6acfb89831801dac7b/lean/Ruliology/CellularAutomata/Rule30ZeroCoastBridge.lean) and [prior work](https://github.com/keithadler/rule30/blob/a4524d7035711789732d98217c55adb6f67d718c/docs/RESULTS.md#prior-work-and-scope). The parallel Formalize session contributed the fifth-band generator and certificate, the initial fifth-gap construction and the reset deadline proofs.

Run `python3 check_mixed.py` here to reproduce the generated certificates and `sh check.sh /path/to/Rule30PrizeKit` to build the proofs, including [the axiom audit](ContinuationAudit.lean).
