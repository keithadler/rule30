# Rule 30 in Lean · Inverse histories up to 340 ticks

**Does the center column ever settle into a repeating pattern?** Start with one live cell and read straight down the middle. This is [Rule 30 Prize Problem 1](https://www.rule30prize.org/). **It remains open.**

![Rule 30 over 32 generations, with the center column highlighted in gold and its bits listed in groups of eight](docs/rule30.svg)

[Research guide](docs/RESULTS.md) · [Prior work](#prior-work) · [Lean proofs](mass/README.md) · [Verify the proofs](#verify-the-proofs) · [Experiments](REPRODUCE.md)

## Findings

The proofs study a possible alternating center column using **B35**, a one-sided model from the [Rule30PrizeKit](https://github.com/WolframInstitute/Rule30PrizeKit). A seed survives as long as its observations follow the model’s rules. A zero marks a reset. Consecutive resets are 6 or 10 ticks apart.

### Reconstructing a B35 seed

Given a later row and a sequence of observations, can an earlier seed produce both? For selected rows, Lean verifies the reconstruction at **332, 334, 336, 338 and 340 ticks**. The proof joins a 158-tick reconstruction to a second stretch of 174–182 ticks while preserving 100 leading bits.

[Moncef Benboubakeur and collaborators](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261126-e2e0e2) previously proved that one surviving row can force many others in a related model. The result here gives explicit reconstruction depths and exact counts for B35. **Whether any finite B35 seed survives forever remains open.**

[Reconstruction](mass/PairTest.lean) · [Combined proof](mass/EndpointTotal.lean) · [Conditional counts](docs/RESULTS.md#counting-survivors)

### A sharp six-step bound for an infinite family

Consider seeds whose resets come every six ticks over a prescribed interval. Let **k** be the position of the highest live bit, counting from zero. For each odd **k ≥ 1,283**, at least one seed in the [specified family](mass/SIX_STEP.md) survives **k − 180** observations. Every seed in that family fails by **k − 174**. At **k = 1,357**, a seed needs all six extra observations.

The proof uses the [84-bit period documented by Krzysztof Woś and Gemini](https://github.com/WolframInstitute/Rule30PrizeKit/blob/d21a0ec7e678d5018ce13e6acfb89831801dac7b/lean/Ruliology/CellularAutomata/Rule30PeriodTwoQuintupleExclusions.lean#L53) to remove one block at a time. Lean checks 241 table entries across 42 residue classes. Induction covers every remaining length. [See the proof](mass/SIX_STEP.md)

### Other constraints on survival

| Result | What Lean proves |
| --- | --- |
| [Starting bits](mass/Frontier273.lean) | If a seed survives forever, one does so with one of two 100-bit prefixes, a fixed 80-bit suffix and k ≥ 273. |
| [Reset patterns](mass/RECURRENCE.md) | If a seed survives forever, at least one pair of triples recurs arbitrarily late. A recurring 6,6 forces both 10,6,6 and 6,6,10. The same holds with 6 and 10 exchanged. |
| [Observation time](mass/EntryProof.lean) | For every k ≥ 699, some candidate still avoids both 6,6 and 10,10 in the tested interval after the test reads two bits of the prefix. |

[Tests at arbitrarily large widths](mass/README.md#which-continuations-can-be-excluded) exclude specified continuations across all 16 residue classes. A surviving seed could still follow a different sequence.

**Open questions.** Must all four triples recur? Can any finite seed survive forever? Ruling out every such seed would prove initial mass divergence, meaning that surviving longer eventually requires more live cells than any fixed starting budget allows.

## Prior work

The [PrizeKit catalog](https://github.com/WolframInstitute/Rule30PrizeKit/blob/d21a0ec7e678d5018ce13e6acfb89831801dac7b/lean/README.md) credits [Gareth Herbert and collaborators](https://github.com/WolframInstitute/Rule30PrizeKit/blob/d21a0ec7e678d5018ce13e6acfb89831801dac7b/lean/README.md#L570) for inverse synchronization, [Emerson Villafuerte and collaborators](https://github.com/WolframInstitute/Rule30PrizeKit/blob/d21a0ec7e678d5018ce13e6acfb89831801dac7b/lean/README.md#L631) for the B35 mass-divergence bridge, [Troy Lowry and OpenAI Codex](https://github.com/WolframInstitute/Rule30PrizeKit/blob/d21a0ec7e678d5018ce13e6acfb89831801dac7b/lean/README.md#L533) for packed reconstruction, and [G.P.J.W. Quint and Gemini](https://github.com/WolframInstitute/Rule30PrizeKit/blob/d21a0ec7e678d5018ce13e6acfb89831801dac7b/lean/README.md#L533) for extensions to that reconstruction. [lhallee/rule30-open](https://github.com/lhallee/rule30-open/blob/d41a1cb0ad3997a8da348c3b66f6a9fa32f5dfb8/Rule30Open/PeriodTwo/GapMass.md#L55-L71) previously reported the mass thresholds used here.

[Sources and differences in scope](docs/RESULTS.md#prior-work-and-scope) · No priority claim is made.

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

## License

Copyright 2026 Keith Adler. Licensed under [Apache-2.0](LICENSE). The Rule30PrizeKit is a separate project, is not included here and is not covered by this license.
