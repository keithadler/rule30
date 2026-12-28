# Rule 30 in Lean

**Does the center column ever settle into a repeating pattern?** Start with one live cell and read straight down the middle. This is [Rule 30 Prize Problem 1](https://www.rule30prize.org/). **It remains open.**

![Rule 30 over 32 generations, with the center column highlighted in gold and its bits listed in groups of eight](docs/rule30.svg)

[Research guide](docs/RESULTS.md) · [Lean proofs](mass/README.md) · [Verify the proofs](#verify-the-proofs) · [Experiments](REPRODUCE.md)

## Findings

The proofs study a possible alternating center column using **B35**, a one-sided model from the [Rule30PrizeKit](https://github.com/WolframInstitute/Rule30PrizeKit). A seed survives as long as its observations follow the model’s rules. A zero marks a reset. Consecutive resets are 6 or 10 ticks apart.

### What if just one seed survives forever?

**One infinite B35 survivor would force at least 1,554,605,830,999 distinct infinite survivors at each of infinitely many widths.** Those widths increase by 16 bits at a time.

At each such width, the seeds share the same first 100 bits and all reach one common row after 332–340 ticks. For that row and time, **every legal sequence of reset gaps occurs exactly once**. Whether even one seed survives forever remains open.

[Lean proof](mass/PairCount.lean) · [Where the number comes from](docs/RESULTS.md#counting-survivors) · [Missing-pair test](mass/PairTest.lean)

### A sharp six-step bound for an infinite family

Consider seeds whose resets come every six ticks over a prescribed interval. Let **k** be the position of the highest live bit, counting from zero. For each odd **k ≥ 1,283**, at least one seed in the [specified family](mass/SIX_STEP.md) survives **k − 180** observations. Every seed in that family fails by **k − 174**. At **k = 1,357**, a seed needs all six extra observations.

An **84-bit repeating block** lets the proof remove one block at a time. Lean checks 241 table entries across 42 residue classes. Induction covers every remaining length. [See the proof](mass/SIX_STEP.md)

### Other constraints on survival

| Result | What Lean proves |
| --- | --- |
| [Starting bits](mass/Frontier273.lean) | If a seed survives forever, one does so with one of two 100-bit prefixes, a fixed 80-bit suffix and k ≥ 273. |
| [Reset patterns](mass/RECURRENCE.md) | If a seed survives forever, at least one pair of triples recurs arbitrarily late. A recurring 6,6 forces both 10,6,6 and 6,6,10. The same holds with 6 and 10 exchanged. |
| [Observation time](mass/EntryProof.lean) | For every k ≥ 699, some candidate still avoids both 6,6 and 10,10 in the tested interval after the test reads two bits of the prefix. |

[Tests at arbitrarily large widths](mass/README.md#which-continuations-can-be-excluded) exclude specified continuations across all 16 residue classes. A surviving seed could still follow a different sequence.

**Open questions.** Must all four triples recur? Can any finite seed survive forever? Ruling out every such seed would prove initial mass divergence, meaning that surviving longer eventually requires more live cells than any fixed starting budget allows.

## Verify the proofs

With Git and [elan](https://github.com/leanprover/elan) installed, run from the repository root. The pinned PrizeKit revision selects Lean 4.35.0.

```sh
git clone https://github.com/WolframInstitute/Rule30PrizeKit.git ../Rule30PrizeKit
git -C ../Rule30PrizeKit checkout d21a0ec7e678d5018ce13e6acfb89831801dac7b
sh mass/check.sh ../Rule30PrizeKit
```

The [check script](mass/check.sh) builds the B35 proofs from source. The [recorded audit](mass/RepeatAudit.txt) covers [152 declarations](mass/RepeatAudit.lean) and lists only `propext`, `Classical.choice` and `Quot.sound`.

## Explore further

[Period-two proofs](lean/TrapEntry.lean) · [Research log](LOG.md) · [Prize requirements](PRIZE_REQUIREMENTS.md) · [Contributors](CONTRIBUTORS.md) · [Seed gap project](https://github.com/keithadler/rule30-seed-gap)
