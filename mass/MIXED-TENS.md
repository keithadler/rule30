# Mixed histories after the second ten-step gap

[Successive ten-step gaps](DRIFT.md) gives an exact nine-bit test after each departure from the six-step clock and improves the third-ten deadline to **3r + 171**. Unrestricted termination remains open.

**Mass divergence remains open.** For either of the two [5,500-bit headers](SINGLE.md#parallel-header-test-and-credit), a survivor with the second ten-step gap detected before the cutoff must complete a third by **3r + 3,960 observations**. Here r + 50 is the number of free low bits under the header. The third gap can lie beyond the free portion.

## What the deadline rules out

For a reset at tick j followed by a ten-step gap, [ThirdGap.third](ThirdGap.lean) forces another complete ten starting at or after j + 10 if the row survives for r + 3,874 + 2j observations. This applies regardless of earlier gap order. The old 22-bit condition fixes the first gaps to 6 then 10. In the [second-gap test](OuterResidual.lean), the next ten starts at j = 16 + i with i + 6 < W ≤ r + 34. Thus j ≤ r + 43. Substitution gives the uniform deadline above. A complete gap includes its closing reset.

[HeaderDeadline](HeaderDeadline.lean) uses the header phase and the earlier six-step deadline. Starting at any reset, advancing by at most seven six-step gaps restores the phase where that deadline applies. If a ten intervenes earlier, the required interruption is already present. [SparseHeader](SparseHeader.lean) counts what must happen after any chosen tick a. Define

    H(0) = a
    H(n + 1) = r + 3,872 + 2 H(n).

Survival for H(n) observations forces at least n distinct ten-step gaps starting at or after a and closing before H(n). This excludes any fixed bound on the number of future tens. The required number grows only logarithmically with the horizon. A history that keeps producing tens could satisfy it.

## Two families with a moving second ten

The parallel Formalize session verified [OuterSlide](OuterSlide.lean) and [OuterExtended](OuterExtended.lean). Both assume the fixed low 22 bits and the specified header. After tick 16 the row follows the six-step clock for A ticks. The next gaps consist of 14 + i sixes, one ten, then N − i sixes, including the closing reset. The ten therefore starts at tick A + 100 + 6i. The theorem statements also require the six-step clock through the first A + 84 observations from tick 16.

| Family | A | Selected r | i | Failure by |
| --- | --- | --- | --- | --- |
| N = 18 | 84 × 2¹⁵⁶ × m | A + 137 through A + 152 | 0 through 18 | A + 256 |
| N = 34 | 84 × 2²⁵² × m | A + 233 through A + 248 | 0 through 34 | A + 352 |

Each family supplies arbitrarily late tests in every residue modulo 16. The progressions differ. These results require a specified stretch of sixes after the ten and cover only the listed positions.

## A smaller remaining test

[MixedBand](MixedBand.lean) certifies a 120-step rewind preserving 5,500 leading bits using a 7,000-bit band. [MixedOrbit](MixedOrbit.lean) and [DeepPrefix](DeepPrefix.lean) prove that if one seed survives forever, some header and residue must allow permanent rows with the following fixed prefix at every sufficiently late index of that residue.

* The first gap is six. The next nine gaps are tens, starting at ticks 6, 16, …, 86.
* The first 102 observations are fixed. Equivalently, the low 102 seed bits are `0x2ace60c95042fe8b1295b64116`, extending the earlier 22-bit residue.

The reconstruction selects a later reset 112 to 120 ticks away. After prescribing 96 ticks, every possible remaining even duration from 16 to 24 admits a legal completion. Its first six observations are fixed.

[TenthGap.tenth_iff](TenthGap.lean) gives an equivalent target for mass divergence. For each of the two headers and each residue p modulo 16, find arbitrarily large m and a finite H excluding all rows with that header, those low 102 bits, and the following tenth gap. Put S = 84 × (2⁶⁶ × (m + 1) + 1) and r = S − 114 + ((p + 14) mod 16). From tick 96, the row follows the six-step clock until it departs at offset j + 6 < S to complete a ten starting at 96 + j. Survival for S + 162 observations forces this condition. The cutoff here is measured from tick 96 and differs from the earlier second-gap cutoff.

**The open step is the eventual exclusion of those rows.** [TenthFloor](TenthFloor.lean) proves that H must exceed r + 50. Even fixing the tenth ten at tick 96 allows every accepted tail of length r − 56 on a saturated row through that horizon. Different tails can use different seeds.

## Attribution and checks

Keith Adler directed the two Codex sessions. Formalize contributed the two moving-position proofs, building on WaveProbeTransfer and the outer header tests. This session contributed the header deadlines, the longer rewind, the fixed 102-bit reduction and the finite realization theorem. The deadline arguments adapt [ResetDeadline](ResetDeadline.lean) and [BoundedTens](BoundedTens.lean). See [prior work and PrizeKit credits](COUNTING.md#credit-and-verification) and [build order](check.sh).
