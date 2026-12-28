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
