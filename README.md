# rule30

Private working repo for the Wolfram Rule 30 Prize problems, starting with Problem 1 (is the center column ever periodic).
Currently: evidence only, no proof of Problem 1 or of the period-2 case. Proved in Lean: the period-1 case, the reduction to Problem 1, and (2026-11-21) a repetition bound for the two columns beside the center (`lean/Repeat.lean`). The public companion repo is keithadler/rule30-seed-gap. See `LOG.md` for what has been done, `PRIZE_REQUIREMENTS.md` for the bar a submission must clear,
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
