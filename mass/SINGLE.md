# One reset index per parity

[Mixed histories after the second ten](MIXED-TENS.md) gives a uniform deadline for a third ten-step gap and a 102-bit restriction on the remaining mass-divergence test. The general case remains open.

**Mass divergence is still open.** [LowReset.lean](LowReset.lean) proves that the following condition is equivalent to mass divergence in the one-sided B35 model.

For each parity and each minimum index M, find one b ≥ M of that parity and a finite H such that **every saturated reset row Y with Y mod 2²² = 0x364116 fails by H**. The even and odd choices can be arbitrarily far apart. The remaining step is to prove that such indices exist.

A saturated reset row has Q = 869,922,706,427,835,735 distinct ancestors. Each starts at an index j in [b, b + 16), reaches Y after b + 464 − j steps, and passes B35 for that duration plus 11 observations. The index of a positive seed is its bit length minus one. See [the earlier 24-start test](MERGERS.md) for the counting bound and the role of the reset.

## Why one index suffices

Suppose a finite seed y passes forever. At **every** b ≥ floor(log₂ y) + 28,200 of matching parity, [LongOrbit](LongOrbit.lean) aligns a reconstruction starting between b − 14 and b. The [6,000-bit certificate](LongBand.lean) rewinds 96 steps while preserving 4,860 leading bits. Combining that with the previous 422 steps permits up to 518 inverse steps.

[EveryReset](EveryReset.lean) chooses a later reset Z of the original orbit, at a distance D of 32, 34, 36, 38 or 40 ticks from the desired reset index b + 464. Every complete legal gap word of duration D gives a permanent saturated row Y at b leading to that same Z. Distinct words require distinct rows. The construction changes the earlier history, so it does not require the original orbit to reset at every even tick.

| D | 32 | 34 | 36 | 38 | 40 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Complete histories | 6 | 5 | 5 | 10 | 7 |

This gives several ways to test for a contradiction. Each test needs arbitrarily late individual starts of each parity.

* [SingleReset](SingleReset.lean) allows up to four surviving saturated rows per common destination and duration in the range 32 through 40.
* [MissingSuffix](MissingSuffix.lean) only requires one missing legal history per destination and even duration in the table. The missing history can depend on both.
* [SaturatedFork](SaturatedFork.lean) forces two distinct rows with gaps 6 then 10 and 10 then 6. They merge after 16 ticks. Both intermediate reset rows and the shared row are saturated at the corresponding shifted indices. The equivalent failure test on the shared row is in [SingleReset](SingleReset.lean).
* Choosing the first order and filling the remaining even duration gives a fixed 22-observation prefix. [OuterBits](OuterBits.lean) identifies its seed residue as 0x364116. This gives the single-index condition above. The additional low-bit requirement applies to this test, not to the count of five rows.

## How far finite examples go

At b ≥ 5,085, the fixed-residue failure test requires H > b − 5,035. [OuterFloor](OuterFloor.lean) plants arbitrary accepted traces within the free bits, and [LowReset](LowReset.lean) transfers that obstruction to saturated rows.

At b ≥ 5,599, [LongFloor](LongFloor.lean) realizes the entire table, separately for each D, through H = b + 2D − 5,535 observations from Y. In particular all seven histories at D = 40 can coexist through b − 5,455 observations. The witnesses can change with b and D. These finite examples leave eventual exclusion open.

## A deadline across 16 consecutive starts

[OuterWindow](OuterWindow.lean) proves that for arbitrarily large k, the **same deadline k + 116** works for all 16 values k ≤ r < k + 16 and both prescribed headers. If the observations from tick 16 for k + 34 ticks are the six-step clock (a reset followed by five ones, repeating), the row fails by the deadline. This conclusion needs no low-bit assumption. It only covers the specified headers and clock continuation.

For the fixed residue 0x364116, the first two gaps are 6 and 10. [OuterResidual](OuterResidual.lean) reduces the header test to rows where another ten-step gap is detectable before the specified cutoff. The detection occurs six ticks into that gap. Proving eventual failure in the mixed case remains open.

## Parallel header test and credit

The Formalize session contributed [OuterBand](OuterBand.lean), [OuterProgress](OuterProgress.lean), [OuterTest](OuterTest.lean), [OuterFloor](OuterFloor.lean), [OuterBits](OuterBits.lean) the outer band generator, [OuterWave](OuterWave.lean), [OuterLate](OuterLate.lean) and OuterResidual. The latter modules specialize the existing WaveRange and WaveMixed arguments. Its separate test fixes one of two 5,500-bit headers and the same low 22 bits. For each header and each residue modulo 16 it suffices to exclude the resulting rows at arbitrarily large free lengths r + 50, where r has the prescribed residue. In this test the header supplies the inverse reconstruction.

Keith Adler directed both OpenAI Codex sessions. This session extended the rewind, proved the simultaneous saturation and individual parity results, and combined them with the fixed residue. See [prior work and PrizeKit attribution](COUNTING.md#credit-and-verification). The new modules are listed in [check.sh](check.sh).
