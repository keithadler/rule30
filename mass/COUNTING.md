# Counting seeds that reach one Rule 30 row

[One reset index per parity](SINGLE.md) reduces the 24-start test to arbitrarily late individual starts and one fixed 22-bit residue. Eventual failure remains open.

[A sharp one-tick boundary](MERGERS.md) gives a strict upper bound at b + 458 and exact finite saturation at b + 459. That test uses 24 consecutive block starts.

**Mass divergence remains open.** If one finite seed passes the one-sided B35 test forever, then for every positive n there are at least **869,922,706,427,835,735 × n** distinct permanent seeds in n consecutive aligned blocks of 16 widths that reach a single row on its orbit. The starts have different widths, so they run for different numbers of ticks.

## The finite upper bound still needed

Write k for a width index. A positive seed x has index floor(log₂ x), one less than its bit length. [CountBudget.lean](CountBudget.lean) proves **CountLift.count_iff**. Mass divergence is equivalent to the following condition.

For every M, find k ≥ M, n > M and a finite H. Set T = k + 16n + 471. For each row Z, count distinct seeds x satisfying all three tests.

1. The index j of x is in [k, k + 16(n + 1)).
2. After T − j ticks, the row is Z.
3. The seed passes B35 for T − j + H observations.

The largest count over Z must be **strictly less than 869,922,706,427,835,735 × n**. The same H works for all Z in this window. The extra 16 indices let the window contain n whole aligned blocks regardless of the unknown starting residue. No parity choice or leading-bit filter is needed.

The proof in one direction uses finite stabilization. If every finite seed fails, one horizon eliminates the finitely many candidates in the window. In the other direction the common row supplied by [cascade](CountBasin.lean) would violate the strict bound for every H. We have no proof of that strict bound at arbitrarily large scales.

## From 1.55 trillion to a shared endpoint

Assume a permanent seed y of index e. [CountLift.progress](CountLift.lean) finds an index i between e + 24,798 and e + 24,812 of the same parity as e. At each start i + 16a the proof rewinds from a later row of y through D = 332 + d ticks, where d is even and between 132 and 140. The longer rewind requires a later starting width than the [earlier trillion result](PairCount.lean).

* **At tick 332** there are at least 31,236 distinct intermediate rows, each reached by 1,554,605,830,999 permanent seeds. Their seed sets are disjoint because evolution is deterministic. [CountGroups.lean](CountGroups.lean)
* **At tick D** at least 186,433,323,487,207,884 distinct permanent seeds of that one starting width reach the same row. They share their leading 100 bits. Counting all complete histories includes those with a gap crossing tick 332, so the total strictly exceeds the product of the two group counts. [CountContradiction.lean](CountContradiction.lean) and [CountArithmetic.lean](CountArithmetic.lean)
* **Across widths** shorten the rewind by 0, 2, …, 14 ticks. The eight counts are bounded below by the numbers of histories of durations 464, 462, …, 450. Their sum gives the block bound. Different indices prevent double counting. Running forward on the original orbit aligns the endpoints of different blocks at any T at least 456 above the exclusive upper index of the last block. [CountBasin.lean](CountBasin.lean)

Separately, [CountLift.parity](CountParity.lean) gives at least 53,932,678,988,074,398 permanent seeds at **each** index of the original parity from e + 24,812 onward.

## Why the large numbers alone give no contradiction

For the fixed endpoint test in [CountContradiction.lean](CountContradiction.lean), the upper bounds on the number of complete histories and reset groups can both be attained. At every index i ≥ 5,077, [CountFloor.lean](CountFloor.lean) constructs finite examples with D = 472 that still pass for i − 5,027 observations after merging. [CountProduct.lean](CountProduct.lean) counts actual seeds across these endpoints. A strict deficit for that test needs H > i − 5,027. This floor concerns the fixed endpoint test, with no assertion about the minimum H for the wider window above.

The parallel Formalize session also proved [Weighted.necessary](DenseOnly.lean). For a nonzero seed, at a reset t with s ≥ 4 and e + t ≤ 2s, survival for t + 19,010s + 1 observations forces at least 651s − 50 distinct blocks of 600s gaps starting at gap offsets 0 through 1,301s. [WeightedPacking.lean](WeightedPacking.lean) counts how branching gap histories contribute to distinct observation words. The estimate holds even if gap frequencies oscillate.

[FiniteGaps.lean](FiniteGaps.lean) shows the limits of combining these tests. An explicit abstract gap sequence simultaneously meets the diversity, frequency swing and palindrome pair conditions at eligible shifts. Each finite prefix is realizable through its closing reset. The seed can depend on the prefix, so this gives no permanent seed.

## Credit and verification

[Moncef Benboubakeur and collaborators](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261126-e2e0e2) previously obtained 4,096 rows at all sufficiently large same-parity widths under a different survival test. See [prior work on inverse histories and the B35 bridge](https://github.com/keithadler/rule30/blob/304fcee1f0c1b37968e5f663798be4e291fb4245/docs/RESULTS.md#prior-work-and-scope), including Gareth Herbert, G.P.J.W. Quint and Emerson Villafuerte. The gap argument uses [@jangsa and OpenAI Codex's PrizeKit packing theorem](GROWTH.md#prior-work-and-attribution).

Keith Adler directed this work with OpenAI Codex. The Formalize session contributed the modules from SplitTable through FiniteGaps. The counting modules use the official PrizeKit bridge and the earlier inverse-history proofs. No priority claim is made. [check.sh](check.sh) lists the build order and [CountAudit.lean](CountAudit.lean) reports the axioms used by the main results.
