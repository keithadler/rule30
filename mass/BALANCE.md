# Balanced mixed histories fail within a linear horizon

**Mass divergence remains open.** The result here concerns the one-sided B35 reset test. It applies at every finite width, including the unbounded widths in the [continuation problem](CONTINUATION.md).

Encode a six-step reset gap by 0 and a ten-step gap by 1. A finite word is **balanced** if any two contiguous blocks of the same length have counts of ones differing by at most one. For example, alternating gaps are balanced. So are many nonperiodic schedules. A word containing both 00 and 11 is already unbalanced.

## Prior work and attribution

The palindrome criterion is classical. [M. Lothaire, *Algebraic Combinatorics on Words*, §2.1, Proposition 2.1.3](https://ii.uni.wroc.pl/~aje/WordEq2017/papers/Lothaire_Algebraic.pdf#page=53) characterizes imbalance by the occurrence of 0w0 and 1w1 with w palindromic. The set of contiguous factors of a finite gap sequence is closed under taking factors, as required there. [GapPalindrome.lean](GapPalindrome.lean) formalizes a shortest-witness argument and records disjoint positions explicitly.

Gareth Herbert with Claude and GPT previously excluded [Sturmian visible neighbours for arbitrary intercepts](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261023-8084e6) and [two blocks ordered by rotation under an endpoint condition](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261125-301e35). [Troy Lowry and Codex](https://github.com/WolframInstitute/Rule30PrizeKit/blob/8ef935cbb7a45834f351fdd503021870e0d94f47/lean/Ruliology/CellularAutomata/Rule30GapRepetitions.lean#L24-L41) discuss the gap-order exclusion for nonadjacent short gaps and cite Bugeaud and Kim. [Mateo Molina and collaborators](https://github.com/WolframInstitute/Rule30PrizeKit/blob/8ef935cbb7a45834f351fdd503021870e0d94f47/lean/README.md#L987) exclude morphic images of standard episturmian tails under a repeat bound. These observations and hypotheses vary across the results.

The focus here is the explicit finite B35 deadline from an arbitrary reset, the interval containing both witnesses and the application to the marker test. See [factor-count credits](GROWTH.md#prior-work-and-attribution) for the earlier stronger general count.

## What a survivor must contain

For a nonzero finite seed y and a reset at tick t, put

    K = ceil((floor(log₂ y) + t + 16) / 6)
    H = t + 420 K + 1.

If the seed survives the first H observations, the next 42 K gaps starting at t are unbalanced. This gives a finite failure deadline for **every balanced tail**, with an arbitrary history before t. It requires no assumption that the tail starts at a particular stage of a recursive construction.

[GapBalance.forced](MixedBalance.lean) gives two **disjoint** blocks in that window

    6,  w, 6
    10, w, 10

where the same sequence w of gap lengths reads the same in both directions. It may be empty. The blocks may occur in either order. For instance, if w is a single ten, the required blocks are (6, 10, 6) and (10, 10, 10). The proof does not prescribe which w occurs. Any permanent survivor would have such pairs arbitrarily late, with potentially different interiors.

[GapBalance.coded_failure](CodedBalance.lean) also handles balanced sequences choosing between any two fixed observation blocks of positive lengths d and d + e. If K > 0 and d K ≥ floor(log₂ y) + t + e + 2d, the trace cannot encode 42 K such choices in balanced order. The two blocks can themselves describe mixed groups of gaps. This statement uses only the finite seed and the indicated part of the trace.

## Proof outline

1. [BalancedFactors](BalancedFactors.lean) orders length-n blocks by their prefix sums. In a balanced word the sum of these prefix sums varies by at most n and distinguishes distinct blocks. Among n + 2 consecutive starts some length-n block repeats. At most one length-n block has both possible next symbols.
2. [BranchSpacing](BranchSpacing.lean) assumes every repeat at indices i < j has length at most j + K − 2. For n equal to 12, 14, 16, 18 and 20 times K, extend a repeat up to the first differing symbol. Its last 12 K symbols form the unique block with two followers. The five resulting copies overlap. The distance between the first two is a period that persists across all five, producing a repeat longer than the assumed bound.
3. [CodedBalance](CodedBalance.lean) derives that repeat bound from the [finite-seed observation comparison](ResetFork.lean) using the official Jen clock. Balance limits the difference in elapsed time between two equal numbers of coded blocks to e. [UnbalancedGaps](UnbalancedGaps.lean) specializes the result to the two legal reset gaps.
4. [GapPalindrome](GapPalindrome.lean) takes a shortest pair of blocks witnessing imbalance. Every proper nonempty prefix has a count difference of exactly one. Comparing prefixes and suffixes forces the common palindromic interior and rules out overlap.

## The remaining mass test

The parallel Formalize session supplied [MarkerBand](MarkerBand.lean), [MarkerLift](MarkerLift.lean), [MarkerCheck](MarkerCheck.lean) and [MarkerFloor](MarkerFloor.lean). A 5500-bit certificate permits a rewind preserving the 4860-bit marker. In a search for a permanent survivor one can now prescribe a reset and gaps **10, 10, 6** at the marker. This replaces three possible initial clock states by one. The construction changes the predecessor history, so these gaps need not occur at those times on the original orbit.

For either tip b and each residue p < 16, take

    S = 84 × (2⁸⁸ × (m + 1) + 1)
    r = S + 26 + ((p + 2) mod 16).

Let Z have the fixed marker above r free bits and the prescribed 26 observations. Let Y be its row after 26 ticks. A long survivor needs another ten starting at j in Y with j + 6 < S, preceded only by sixes. The checked finite search in MarkerCheck still has exponentially many words. MarkerFloor shows that excluding all such candidates in the original marker test needs more than r − 26 observations from Y.

[GapBalance.mass_iff](MixedBalance.lean) proves it suffices, for each b and p and arbitrarily large m, to find a finite H excluding all such Y that satisfy the pair condition at the closing reset j + 10 and at every subsequent reset through H. Each pair is sought in its own 42 K window. These windows may extend beyond H. The theorem `reduce` supplies the larger finite deadline needed to justify this filter. The lower bound in MarkerFloor concerns the test before adding this filter.

**The unproved step is excluding histories that keep producing these pairs.** Imbalance by itself is compatible with the legal gap rules. For example, repeating 6, 6, 10, 10 supplies both pairs with empty interior, although a periodic tail is separately excluded.

## Verification and sources

Run `python3 check_mixed.py` in this directory to regenerate the marker certificates and `sh check.sh /path/to/Rule30PrizeKit` for the full build. [BalanceAudit](BalanceAudit.lean) prints dependencies for 20 results. The proofs build on the pinned [Rule30PrizeKit](https://github.com/WolframInstitute/Rule30PrizeKit/tree/d21a0ec7e678d5018ce13e6acfb89831801dac7b/lean/Ruliology/CellularAutomata) and the [earlier work credited here](https://github.com/keithadler/rule30/blob/a4524d7035711789732d98217c55adb6f67d718c/docs/RESULTS.md#prior-work-and-scope).
