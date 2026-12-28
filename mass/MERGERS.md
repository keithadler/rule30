# A sharp one-tick boundary for common rows

[One reset index per parity](SINGLE.md) reduces the 24-start test to arbitrarily late individual starts and one fixed 22-bit residue. Eventual failure remains open.

**Mass divergence remains open.** The strict inequality holds one tick before the first possible saturation. At the critical tick equality occurs at every sufficiently large starting index, even with a growing finite survival requirement.

## The count

Fix b and take seeds whose width indices j = floor(log₂ x) lie in [b, b + 16). For one chosen row Z, count distinct seeds that reach Z after T − j ticks and pass the one-sided B35 test for T − j + H observations. The seeds start at different widths. T is the common final width index.

Let Q = 869,922,706,427,835,735. The following upper bounds hold for every Z when H ≥ 16.

| Final index T | Upper bound | Consequence |
| --- | ---: | --- |
| b + 458 | 728,664,461,441,682,749 | Strictly below Q |
| b + 459 | Q | Exceeding the preceding bound requires a reset five ticks later |

[The ceiling proof](BasinCap.lean) aligns the rows to a common reset. If no reset occurs in the first six observations at Z, the ten-step gap crossing the merge determines a previous common reset. Counting histories separately across starting indices gives the bounds. [BasinSharp](BasinSharp.lean) attains Q at H = 16.

[SharpFloor](SharpFloor.lean) extends attainment to **every b ≥ 5,085 and every 16 ≤ H ≤ b − 5,030**. The proof plants a surviving trace in the free bits of a reset row, lifts the full set of ancestors and uses the forced five observations preceding the reset to identify their common row. Thus an attempt to prove a strict bound at b + 459 needs H > b − 5,030. Different b may use different seeds.

## What would finish the argument

[BasinWindow](BasinWindow.lean) shows that one permanent seed y forces a block attaining Q with permanent seeds for some b in **every** interval [k, k + 23] once k ≥ floor(log₂ y) + 24,812. This is why the strict bound at b + 458 falls one tick short.

[SharpReset](SharpReset.lean) proves an equivalent test for mass divergence. Find arbitrarily large k and one H ≥ 11 such that, for every b in [k, k + 23], every row Y passing B35 for H observations has fewer than Q ancestors of the following kind.

* Their starting indices j lie in [b, b + 16).
* They reach Y after b + 464 − j ticks.
* They pass B35 through the first 11 observations from Y, including the entire approach.

Only Y needs the longer check. The five observations before this reset are forced, and the trace together with the endpoint uniquely determines the row five ticks earlier. In the other direction a full group at b + 459 must reach a reset at b + 464. The proof transfers the longer survival test in both directions. **Excluding these saturated resets at arbitrarily large scales is still open.**

## Wider windows

For the [original window](COUNTING.md) of n + 1 blocks and H ≥ 20, [VariableCap](VariableCap.lean) counts the contribution from the final r + 1 blocks, 0 ≤ r ≤ n. A common future reset lies within nine ticks. Histories ending there have length at most 480 + 16r, and the length records the starting index. [BasinTree](BasinTree.lean), [BasinSize](BasinSize.lean) and [BasinGrowth](BasinGrowth.lean) bound their number by

    5^r × 4,738,217,889,020,654,369 − 1.

This is strictly below nQ when n ≥ 6 × 5^r. For n ≥ 12 × 5^r it is below half of nQ. [BasinCut](BasinCut.lean) and [Earlier](Earlier.lean) give the remaining test on the earlier indices. This removes a logarithmically growing tail, leaving most of the window. [SavingFloor](SavingFloor.lean) also shows that a strict full-window bound requires k < 50,095 + 16n + max(H, 1), by transferring a finite surviving seed through [HorizonOrbit](HorizonOrbit.lean) and [FiniteBasin](FiniteBasin.lean).

## Attribution

Keith Adler directed the work with OpenAI Codex. The parallel Formalize session contributed BasinCap, [BasinAdvance](BasinAdvance.lean), BasinSharp and BasinWindow. This session contributed the variable-length upper bound, finite transfer, extended attainment and reset equivalence. See the [earlier multiplicity and PrizeKit credits](COUNTING.md#credit-and-verification). These results concern the one-sided B35 test. No priority claim is made.
