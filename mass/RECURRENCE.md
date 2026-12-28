# Which reset triples have to recur?

In the one-sided B35 model a reset is a zero observation. Each gap to the next reset lasts six or ten ticks. A triple recurs if its starting reset occurs arbitrarily late along the **same** orbit.

## What follows from infinite survival

[MixedClock.flanks and MixedClock.paired](FourTriples.lean) apply to every finite initial seed whose B35 trace survives forever. At least one whole row of this table must recur. Within each row all three statements are equivalent.

| Repeated gap | Triple entering a run | Triple leaving a run |
| --- | --- | --- |
| 6,6 recurs | 10,6,6 recurs | 6,6,10 recurs |
| 10,10 recurs | 6,10,10 recurs | 10,10,6 recurs |

The proof tracks whether a pair at a reset is a particular double, such as 6,6. Unequal pairs recur by the [finite window theorem](GapPairs.lean), so the answer is repeatedly negative. If it is also repeatedly positive, there must be arbitrarily late changes in each direction. These changes give the two triples. Equal pairs also recur, so at least one kind of double recurs.

This leaves three possible recurrence patterns. Exactly the first row recurs, exactly the second row recurs, or both rows recur. The first two possibilities remain open. The periodic gap sequence repeating 6,6,10 illustrates why the pair argument alone cannot establish all four. This symbolic example makes no claim about realizability by a finite Rule 30 seed.

## Two equivalent tests for all four

[FourTriples.lean](FourTriples.lean) gives two finite tests. Each equivalence requires successful tests at arbitrarily large scales. A single finite certificate cannot establish that quantifier.

For a chosen gap a, a row passes the rejection test at horizon H if it fails B35 by H or exhibits a,a starting at a reset t with 98 ≤ t and t + 16 < H. The second condition uses the bit at t + 6 to determine the first gap and the bit six ticks after the next reset to determine the second.

### Four indices per parity

For each a in {6,10} and each parity, choose arbitrarily large n of that parity and a horizon H. Check every row at highest bit indices n, n+2, n+4 and n+6 with either representative head and the fixed 80-bit suffix. Every row must pass the rejection test. The horizon and n may depend on the gap and parity.

[Frame80.synchronized](PhaseTransfer.lean) constructs a row that agrees exactly at tick 98 with the original orbit at a known later time. The head visits a representative at one of the four indices. Any surviving row with a double after synchronization transfers that double back to the original orbit. In the other direction, a finite collection of rows admits a common deadline if each row eventually fails or produces the double. This proves `MixedClock.four_screens`.

### A fixed suffix with a 1,200-bit head

If a double stops occurring, follow the same surviving orbit to a reset starting a run of the other double and then a change. The next four gaps and the low bits are forced there.

| Eventually absent | Four gaps at the selected reset | Low bits of the reset row |
| --- | --- | --- |
| 6,6 | 10,10,6,10 | 37 bits equal to `0x2b06c8156` |
| 10,10 | 6,6,10,6 | 29 bits equal to `0x1fb17116` |

For every sufficiently large N, some such reset row has one of the [16 allowed 1,200-bit heads](Band1200.lean) with q bits below it, where N ≤ q < 4N + 873. The row survives forever and avoids the missing double from tick zero. The range comes from finding an equal pair and then a later unequal pair using two applications of the window theorem. The change between them locates the marker.

The alternative test checks both rows of the table separately. For arbitrarily large N, all candidates with the indicated suffix and head in this range must pass the rejection test by some common H. See `sparse_windows`, `low` and `recurrence_iff`.

## Remaining mass-divergence question

Even if every infinite survivor exhibits all four triples, a survivor exhibiting all four would still contradict initial mass divergence. [Frame80.mass_iff_screens](Frontier265.lean) separates the two recurrence tests from the remaining task of excluding such a survivor among the restricted candidates at index 265 or higher.

## Tighter chain tests

[MixedClock.tight](SparseChain.lean) counts how many different observation prefixes can arise at resets. If 6,6 is absent, each 6 must be followed by a 10. Reading from a reset, consume either a single 10 or the block 6,10. This gives lengths 10 and 16. If 10,10 is absent, use lengths 6 and 16. With no restriction, use 6 and 10.

For lengths u and v set C(n) = 1 for n ≤ 0 and C(n) = C(n−u) + C(n−v) otherwise. The first six observations at a reset are fixed. Two reset starts with the same block index therefore agree for at least n + 6 observations. There are four possible even phases modulo eight. Among 4C(n) + 1 reset starts two must agree in phase and index. Since gaps last at most ten ticks, their separation is at most 40C(n).

For a chain of N + 1 pairs put R = 40C(8N+3). The bounds below follow by evaluating the recurrence. They measure separation of top indices, not the number of rows tested.

| Pairs | Earlier bound | Unrestricted | Missing 6,6 | Missing 10,10 |
| ---: | ---: | ---: | ---: | ---: |
| 5 | 5,120 | 1,320 | 360 | 720 |
| 9 | 327,680 | 22,400 | 2,200 | 6,000 |
| 17 | 335,544,320 | 6,472,120 | 74,480 | 476,440 |

In the [chain test](README.md#branching-and-mixed-schedules), replace the separation bound by j−i ≤ R and the upper index bound by j+8N ≤ 4s+2R. The four possible final differences remain 100, 102, 104 and 106. For each admissible chain of indices, a single impossible step and suffix suffices to break the chain.

For a missing double, both reconstructed rows must still avoid that double from observation index 98 until the test horizon, counting only starts t with t+16 < H. [ForkChain.lean](ForkChain.lean) retains the time at which a reconstructed row joins the source orbit. That time is at most 98, so the restriction transfers to every link.

The equivalence `break_four` requires successful breaks in both missing-double cases for each representative head at arbitrarily large starting indices. The unrestricted equivalence `break_mass` uses the same test with both doubles allowed. The proofs establish these equivalences. The required unbounded exclusions remain open.

## Eight-tick merge bounds

Let F be the one-sided update. Suppose x and z agree in their lowest r bits and differ at bit r. The observations first differ at time r. An eight-tick merge at d means F applied d + 8 times to x equals F applied d times to z. Equality persists under subsequent updates.

[Frame80.cut8](ChainCut.lean) assumes r ≥ 12 and survival for r + 24 observations of x and r + 16 of z. It proves d ≥ r − 1. In particular the comparison at ticks 106 and 98 cannot witness a merge for any of the four final split positions 100, 102, 104 and 106.

[ReverseCut.lean](ReverseCut.lean) uses the common reset at r − 6. Two rows with distinct observations at r must make opposite choices of gap at this reset. The proof checks the admissible words around that choice and compares observations eight ticks apart.

| Theorem | Implication |
| --- | --- |
| `forced_face` | If d ≤ r, the gaps in x from r − 6 are 6,6,6. The corresponding first gap in z is 10. |
| `reverse_tens` | If x reads one at r and d ≤ r + 6, the first two gaps in x from r − 6 are 10,10. |
| `delayed_merge` | If neither local word contains 6,6, then d ≥ r + 11. If x reads zero at r, then d ≥ r + 19. |

These three statements use r ≥ 12 and survival for r + 31 observations of x and r + 23 of z. The two local words start at r − 6 and have lengths 37 and 29 respectively. A double six is witnessed by three zeros spaced six ticks apart, all within the word.

For the [chain tests](#tighter-chain-tests), `finite_delay` gives both delay bounds directly when r ≥ 104, H ≥ r + 35 and neither row is rejected by the missing-6,6 test at H. The restriction r ≥ 104 ensures the entire comparison starts at or after tick 98. For r = 100 or 102, the common reset is earlier, so the same argument needs additional information. No sharpness claim is made for the two delay bounds.

The weaker bound `all_final_positions` covers r ≥ 98, including all four final positions. It needs H ≥ r + 31, survival of z and only the missing-6,6 test on x. A merge by d = r would force a second and third six-tick gap in x starting at r itself. That double is visible even when the first reset falls before 98.

| First differing bit r | Baseline d | Only x avoids 6,6 | Both avoid 6,6 | Both avoid 6,6 and x reads zero at r |
| ---: | ---: | ---: | ---: | ---: |
| 100 | ≥ 99 | ≥ 101 | ≥ 101 | ≥ 101 |
| 102 | ≥ 101 | ≥ 103 | ≥ 103 | ≥ 103 |
| 104 | ≥ 103 | ≥ 105 | ≥ 115 | ≥ 123 |
| 106 | ≥ 105 | ≥ 107 | ≥ 117 | ≥ 125 |

The table assumes H ≥ r + 35 throughout. Entries are proved lower bounds.

## How long the tests must run

The trace bijection gives a way to build rows that pass short tests. At top index k, the leading 100 bits begin at q = k − 99. Any legal trace of length q fixes the q low bits. Appending the chosen head leaves those observations unchanged.

[FreePrefix.pair](FreePrefix.lean) applies to either representative head, any of the twelve prescribed suffixes, and either forbidden double a,a. Let b denote the other gap length. For i ≥ 200 + 8n and j > i, it constructs two rows at top indices i and j that first differ at bit 100 + 8n. Both survive through H ≤ i − 99, with no forbidden double detected by the finite test after tick 98.

The two words start with a common prefix of 94 or 102 observations depending on the parity of n. They then share repeated a,b blocks. At the chosen split one word starts a gap of length a, the other starts a gap of length b. The remaining gaps can all have length b. The first disagreement comes six ticks into the differing gaps. This construction proves the following necessary conditions.

| Test | Hypotheses | Required horizon |
| --- | --- | --- |
| Four nearby indices | Starting index n ≥ 200 | H + 99 > n |
| Four nearby indices | Starting index n ≥ 693 | H ≥ n − 90 |
| Independent pairs, either missing double | s ≥ 200, R = radius(a,N) | H + 8N + 107 > 4s + 2R |
| Independent pairs, unrestricted | s ≥ 200, R = radius(0,N) | H + 8N + 107 > 4s + 2R |
| [Shared orbit](OrbitScreen.lean), unrestricted | s ≥ 1209, H ≥ 130 + 8N, R = radius(0,N) | H + 16N + 1048 > 4s + 2R |

For independent pairs the construction uses separation eight and the final split position 100. The shared-orbit proof uses separation sixteen and requires the reconstructed rows to join the same orbit. These lower bounds describe limitations of the tests. They do not exhibit infinite survivors.

### Reading the first two head bits

[HeadEntry.every_width](EntryProof.lean) constructs a row at each k ≥ 699 that survives k − 97 observations. Neither double gap is detected in the tested portion. Seven [checked traces](HeadEntry.lean) cover all 325 spatial residues, with a choice of leading pattern that matches the first two bits at the boundary.

The largest of the four indices n, n + 2, n + 4 and n + 6 is k = n + 6. Its row passes through H = n − 91, so [HeadEntry.necessary](EntryProof.lean) forces H ≥ n − 90. The construction allows the row to change with k.

[PackedHeads.screens272](Screen272.lean) verifies the windows starting at 265 and 266 by H = 192. The [new frontier](Frontier273.lean) retains the mixed-history conditions. These finite windows leave the unbounded recurrence question open.
