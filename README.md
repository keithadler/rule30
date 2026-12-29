# Rule 30 in Lean

[Adjacent zeros at bits 8 and 9](mass/WHITE.md) gives a sharp 54-tick deadline for 1,048,576 seeds and an exponentially decreasing bound on the fraction of avoiding prefixes. Mass divergence remains open.

[Switching between six and ten](mass/SWITCHING.md) gives a Lean proof of table failure when at most log₂(2n) of the first n adjacent gap pairs repeat and n exceeds an explicit seed-dependent cutoff. Mass divergence remains open.

[Frequent tens and the 448-entry test](mass/FREQUENT-TENS.md) excludes doubling runs of ten-step gaps with arbitrarily chosen mixed intervals of bounded relative duration. Mass divergence remains open.

[Interior departures](mass/INTERIOR.md) gives an exact 448-entry test and a failure bound for sparse mixed histories. Staying below the header eventually holds even without survival. Mass divergence remains open.

[Successive ten-step gaps](mass/DRIFT.md) gives an exact nine-bit test after each departure from the six-step clock and improves the third-ten deadline to **3r + 171**. Unrestricted termination remains open.

[Mixed histories after the second ten](mass/MIXED-TENS.md) gives a uniform deadline for a third ten-step gap and a 102-bit restriction on the remaining mass-divergence test. The general case remains open.

[One reset index per parity](mass/SINGLE.md) reduces the 24-start test to arbitrarily late individual starts and one fixed 22-bit residue. Eventual failure remains open.

[A sharp one-tick boundary](mass/MERGERS.md) gives a strict upper bound at b + 458 and exact finite saturation at b + 459. That test uses 24 consecutive block starts.

This research branch studies whether the Rule 30 center column eventually becomes periodic. **Problem 1 and mass divergence remain open.**

[Counting seeds that reach one row](mass/COUNTING.md) gives a conditional lower bound of 869,922,706,427,835,735 permanent seeds per aligned block of 16 widths. The strict upper bound needed for a contradiction remains open.

[Unbalanced mixed histories](mass/GROWTH.md) applies factor counts to the frequency of ten-step gaps. [Prior work](mass/GROWTH.md#prior-work-and-attribution) includes a stronger general counting bound by @jangsa and OpenAI Codex.

[Balanced mixed histories](mass/BALANCE.md) gives a linear failure deadline at every width and a pair of disjoint gap patterns that any permanent survivor must produce arbitrarily late.

[After the fifth ten-step gap](mass/CONTINUATION.md) reduces the common continuation to three clock states and proves a sharp deadline at unbounded widths for histories with a long run of six-step gaps. See the [public overview and prior work](https://github.com/keithadler/rule30/tree/main#prior-work).

Proved in Lean: the period-1 case, the reduction to Problem 1, and (2026-11-21) a repetition bound for the two columns beside the center (`lean/Repeat.lean`). The public companion repo is keithadler/rule30-seed-gap. See `LOG.md` for what has been done, `PRIZE_REQUIREMENTS.md` for the bar a submission must clear,
`REPRODUCE.md` to rerun everything, `CONTRIBUTORS.md` for who and what contributed.

### Period 2 in the main trap

[LeftTrap](lean/LeftTrap.lean) and [TrapEntry](lean/TrapEntry.lean)
prove that every row in T35 under the alternating-center hypothesis
has a live cell 110 to 140 places left of center. At an event the
stronger interval 120 to 130 holds. Run `cd lean && lake build TrapEntry`.
The [log](LOG.md) records the remaining unbounded-width question.

### Mass divergence with the official PrizeKit

[Mass proofs and reproduction](mass/README.md) give exact B35 thresholds
for budgets 25 and 36, and two equivalences to arbitrarily late failures
of minimum-mass seeds. Mass divergence remains open.

[When deleting the extra cell works](mass/README.md#when-deleting-the-extra-cell-works)
gives the six-step trace test, a checked counterexample at 105, a successful
deletion at 107, and the exact threshold at mass 43. The data through
200 observations is experimental.

## License

Copyright 2026 Keith Adler. Licensed under [Apache-2.0](LICENSE). The Rule30PrizeKit is a separate project, is not included here and is not covered by this license.
