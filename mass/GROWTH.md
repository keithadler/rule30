# How much variety must an unbalanced survivor have?

[Weighted gap counting](COUNTING.md#why-the-large-numbers-alone-give-no-contradiction) now forces diversity even in the frequency swing case. An abstract sequence passes all three pattern tests simultaneously.

**Mass divergence remains open.** The new finite tests apply even when the [mandatory palindrome pairs](BALANCE.md) keep appearing. They exclude some unbalanced schedules with an irregular order of the pairs.

## Prior work and attribution

**The general factor count is already stronger in the PrizeKit.** The [catalog](https://github.com/WolframInstitute/Rule30PrizeKit/blob/8ef935cbb7a45834f351fdd503021870e0d94f47/lean/README.md#L987-L988) credits @jangsa with OpenAI Codex for [Rule30MaskedPacking.packing](https://github.com/WolframInstitute/Rule30PrizeKit/blob/8ef935cbb7a45834f351fdd503021870e0d94f47/lean/Ruliology/CellularAutomata/Rule30MaskedPacking.lean#L319-L320), building on Mateo Molina, Gemini, GPT and Claude's [repeat bound](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261215-ffb4cc). If a repeat of length d at starts i < j satisfies d ≤ j + E, their theorem gives at least N + floor(N/5) − E distinct length-N factors starting by 2N + E. [Dusty Galindo with OpenAI Codex](https://github.com/WolframInstitute/Rule30PrizeKit/blob/8ef935cbb7a45834f351fdd503021870e0d94f47/lean/README.md#L1061) applied the packing theorem to adjacent columns, mirrors and periodic walls. The adjacent-column result counts joint readings.

[PackingCredit.lean](PackingCredit.lean) checks that the PrizeKit theorem applies directly to the definitions here. With E = floor(log₂ y) + t it improves the local 1.1N estimate throughout its stated range. With E = 41s and N = 600s it gives 679s factors starting by 1241s, compared with the 630s + 1 needed here for s ≥ 4. This second comparison assumes the repeat bound. The [gap-duration argument](GapComplexity.lean) obtains it for the finite word with distinct end markers when the specified drop is absent. The local counting proof is an alternative derivation.

**Earlier Rule 30 inputs.** Erica Jen's [1986 argument](https://github.com/WolframInstitute/Rule30PrizeKit/blob/8ef935cbb7a45834f351fdd503021870e0d94f47/lean/Ruliology/CellularAutomata/Rule30Jen.lean#L3-L15) underlies the kit's [zero-boundary clock](https://github.com/WolframInstitute/Rule30PrizeKit/blob/8ef935cbb7a45834f351fdd503021870e0d94f47/lean/Ruliology/CellularAutomata/Rule30ZeroBoundary.lean#L1257-L1266). [David Condrey with OpenAI Codex and later contributors](https://github.com/WolframInstitute/Rule30PrizeKit/blob/8ef935cbb7a45834f351fdd503021870e0d94f47/lean/README.md#L424) gave quantitative driven-left windows. [Troy Lowry with OpenAI Codex](https://github.com/WolframInstitute/Rule30PrizeKit/blob/8ef935cbb7a45834f351fdd503021870e0d94f47/lean/Ruliology/CellularAutomata/Rule30GapRepetitions.lean#L7-L41) treated early repeats, including gap order with a restriction on adjacent short gaps. [Gareth Herbert and collaborators](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261110-144e6e) and [Mateo Molina and collaborators](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261208-5aedab) established earlier complexity bounds for constrained free words and constant-wall heads. The [B35 bridge](https://github.com/WolframInstitute/Rule30PrizeKit/blob/8ef935cbb7a45834f351fdd503021870e0d94f47/lean/README.md#L645) credits Emerson Villafuerte, Codex and Antigravity, with extensions by G.P.J.W. Quint and Gemini.

**Scope of this branch.** Keith Adler directed the project with OpenAI Codex, including the parallel Formalize session. The applications here concern unrestricted B35 gap order, explicit frequency-drop thresholds, the two orders of a 44-tick word and their connection to the finite mass test. No priority claim is made for those applications or for the underlying combinatorics.

## A family with the pairs built in

Start with two triples of reset gaps A = (6, 6, 6) and B = (10, 6, 10). Both have the same one-gap interior. Choose either AB or BA at each step. Each choice takes 44 ticks and supplies both required palindromes. The resulting gap word is unbalanced, since equal-length blocks A and B differ by two tens.

Write y for a nonzero finite seed, t for the starting tick and K for any natural number with 44 K ≥ floor(log₂ y) + t. For every N ≥ 80(K + 1), a trace realizing the first floor(3.3 N) choices must have **more than 1.1 N distinct length-N order words** starting at indices 0 through floor(2.3 N). An order word records just the choices AB and BA. If there are too few, the proposed trace already fails to match by the end of those choices. See [paired_failure](PairedBlocks.lean).

For example, take AB as the background and let a fixed pattern of width w, with 1 ≤ w ≤ floor(N/10), change some choices to BA. Allow irregular spacing, subject to each tested N-window meeting at most one copy of the pattern. Even counting copies clipped at either end, there are at most N + w possible windows, including the unchanged background. [sparse_failure](SparseOrders.lean) rules out this family. An unrestricted choice between AB and BA remains possible under this test.

## A test for arbitrary mixed histories

For a reset at t, choose an integer s ≥ 4 with 2s ≥ floor(log₂ y) + t. If y survives through the first t + 19010s + 1 observations, [swing](DensitySwing.lean) proves at least one of the following.

* There are at least **630s + 1 distinct blocks of 600s gaps** starting at gap indices 0 through 1301s relative to that reset.
* For some j with 61s < j and 2j ≤ 1901s, the first j gaps contain more than 61s additional tens compared with the next j gaps. The fraction of tens drops by **more than 1/32** when the sample grows from j to 2j.

The second statement compares two samples beginning at the same reset. It is a drop in absolute frequency, measured in percentage points. No limit of that frequency is assumed. If the frequency does converge, such drops cannot persist at unbounded scales. Thus a permanent survivor with convergent frequency would need the first alternative at every sufficiently large scale. The formal [recurrent theorem](DensitySwing.lean) states the contrapositive in integer arithmetic.

## Why counting works

[FactorBound](FactorBound.lean) treats the binary observation trace even without a survival hypothesis. In any nonzero seed's trace starting at t, for N ≥ 80(floor(log₂ y) + t + 1), the first floor(3.3 N) observations contain at least N + floor(N/10) + 1 distinct length-N words. The proof uses the [finite-seed comparison](ResetFork.lean) derived from the PrizeKit's Jen clock.

1. Two identical words at starts i < j cannot agree for more than j + K symbols when the starting offset and seed fit the bound K.
2. With too few distinct factors, extending early repetitions to their first mismatch gives factors with two different following symbols. [FactorReturns](FactorReturns.lean) locates those factors in overlapping intervals. If there were only one such factor at a given length, its repeated copies would propagate a common period too far.
3. [FactorGrowth](FactorGrowth.lean) counts how two distinct factors with two followers each increase the number of words at the next length. Iterating gives the lower bound.
4. For reset gaps, sixes and tens take different amounts of time. [GapComplexity](GapComplexity.lean) shows that unusually long repeated gap blocks require a compensating excess of tens in the first of two adjacent blocks. This gives the frequency alternative. For equal-duration blocks the extra alternative is unnecessary.

## Connection to mass divergence

Use the [same widths and prescribed marker history](BALANCE.md#the-remaining-mass-test). Let Y be the row after the prescribed 10, 10, 6. Put b₀ = r + 4886 where r is the number of free bits under the marker. For L ≥ b₀, require the gap test for each scale b₀ ≤ s ≤ L and reset t with b₀ + t ≤ 2s. This includes the closing reset of the compulsory next ten at scale b₀.

[FactorGrowth.mass_iff](MixedGrowth.lean) reduces the open direction to finding, for each tip and residue and arbitrarily large selected widths, finite L and H excluding all Y passing both the earlier pair conditions and these gap tests. Checking those additional conditions can look beyond H. The proof allows max(H, 19012 L + 1) observations to recover the earlier exclusion. **We still have to rule out histories that supply enough distinct words or keep producing the frequency drops.** These properties alone do not imply a contradiction.

## Limits of the earlier pair test

The parallel Formalize session contributed [SharedPair](SharedPair.lean), [SharedPairFloor](SharedPairFloor.lean) and [PairSpacing](PairSpacing.lean). A single planted AB can satisfy many earlier reset tests on the same marker row, even after an arbitrary complete middle word that fits. For the previous pair test, success requires H ≥ r − 26 − 40. The reflection argument separately limits how much two gap palindromes with different centers may overlap. It does not prevent disjoint pairs.

## Reproduction

Run `sh check.sh /path/to/Rule30PrizeKit` here. [GrowthAudit](GrowthAudit.lean) checks the axiom dependencies of 27 results. These are local extensions of the pinned [Rule30PrizeKit](https://github.com/WolframInstitute/Rule30PrizeKit/tree/d21a0ec7e678d5018ce13e6acfb89831801dac7b/lean/Ruliology/CellularAutomata). See also [prior work and scope](https://github.com/keithadler/rule30/blob/a4524d7035711789732d98217c55adb6f67d718c/docs/RESULTS.md#prior-work-and-scope).
