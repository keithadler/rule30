# Rule 30 research guide

[Wolfram’s Rule 30 Prize](https://www.rule30prize.org/) asks whether the center column produced by a single live cell ever becomes periodic. This repository studies Problem 1, especially the possibility of an alternating center column.

**Problem 1 remains open.** The results below concern the one-sided B35 model from the [Rule30PrizeKit](https://github.com/WolframInstitute/Rule30PrizeKit). A seed passes a horizon of H if its first H observations obey the model’s rules. Its initial mass is the number of live bits in the starting row. Mass divergence would mean that every fixed mass budget eventually becomes insufficient.

[Overview and verification](../README.md) · [B35 proof index](../mass/README.md) · [Prior work](#prior-work-and-scope)

## Prior work and scope

**Multiplicity.** In the [November 26 submission R30-20261126-e2e0e2](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261126-e2e0e2), Moncef Benboubakeur and collaborators prove that an immortal white-wall row of width n implies at least 4,096 immortal rows at every same-parity width from n + 390 onward. That survival condition concerns the wall-adjacent cell at even ticks. The B35 theorem below imposes a specific reset rule and selects widths spaced 16 bits apart. The counts do not measure the same claim.

**Inverse histories.** The [PrizeKit catalog](https://github.com/WolframInstitute/Rule30PrizeKit/blob/d21a0ec7e678d5018ce13e6acfb89831801dac7b/lean/README.md#L570) credits Gareth Herbert and collaborators for late twins and synchronization, and G.P.J.W. Quint and Gemini for subsequent extensions. The kit already gives [uniqueness of the ancestor under the history hypothesis](https://github.com/WolframInstitute/Rule30PrizeKit/blob/d21a0ec7e678d5018ce13e6acfb89831801dac7b/lean/Ruliology/CellularAutomata/Rule30ZeroCoastBridge.lean#L6691-L6705). Its [B35 bridge](https://github.com/WolframInstitute/Rule30PrizeKit/blob/d21a0ec7e678d5018ce13e6acfb89831801dac7b/lean/README.md#L631) credits Emerson Villafuerte and collaborators, with further equivalences and counts by Quint and Gemini.

Here [Endpoint.recover](../mass/PairTest.lean) reconstructs 174–182 ticks in steps of two at the selected phases. [Endpoint.combine](../mass/EndpointTotal.lean) prepends 158 ticks, giving the five depths below. The [survivor theorem](../mass/PairCount.lean) uses a reset to choose one depth at each width. It does not assert that every endpoint works at every depth.

**Periodic gaps.** Krzysztof Woś and Gemini documented the [84- and 155-bit periods](https://github.com/WolframInstitute/Rule30PrizeKit/blob/d21a0ec7e678d5018ce13e6acfb89831801dac7b/lean/Ruliology/CellularAutomata/Rule30PeriodTwoQuintupleExclusions.lean) for repeated six- and ten-tick gaps and the [325-bit period](https://github.com/WolframInstitute/Rule30PrizeKit/blob/d21a0ec7e678d5018ce13e6acfb89831801dac7b/lean/Ruliology/CellularAutomata/Rule30PeriodTwoPreperiodicWalls.lean) for alternating gaps. Troy Lowry and OpenAI Codex also give a 325-column period for alternating gaps in [PeriodicThreeFive](https://github.com/WolframInstitute/Rule30PrizeKit/blob/d21a0ec7e678d5018ce13e6acfb89831801dac7b/lean/README.md#L654). The [six-step result here](../mass/SIX_STEP.md) gives a sharp deadline for a specified family of finite seeds.

**Mass thresholds.** The [table in lhallee/rule30-open](https://github.com/lhallee/rule30-open/blob/d41a1cb0ad3997a8da348c3b66f6a9fa32f5dfb8/Rule30Open/PeriodTwo/GapMass.md#L55-L71) includes 25 → 72, 36 → 100, 42 → 120 and 43 → 123, where each arrow maps a starting mass budget to the least excluding horizon. That project also provides a [Lean proof for 40 → 116](https://github.com/lhallee/rule30-open/blob/d41a1cb0ad3997a8da348c3b66f6a9fa32f5dfb8/Rule30Open/PeriodTwo/GapMass.lean). The local proofs cover [25 and 36](../mass/MassFrontier.lean) and [42 and 43](../mass/EarlyExit.lean#L279-L305). No priority claim is made for the values or their formalization.

### Related work on the research branch

The separate [B35 gap-frequency analysis](https://github.com/keithadler/rule30/blob/2101332f32f8481d59f3adaf90adef091b252929/mass/GROWTH.md) uses a counting argument with substantial prior work. The [PrizeKit catalog](https://github.com/WolframInstitute/Rule30PrizeKit/blob/8ef935cbb7a45834f351fdd503021870e0d94f47/lean/README.md#L987-L988) credits Mateo Molina and collaborators for the repeat bound and @jangsa with OpenAI Codex for the stronger general packing theorem. [Dusty Galindo with OpenAI Codex](https://github.com/WolframInstitute/Rule30PrizeKit/blob/8ef935cbb7a45834f351fdd503021870e0d94f47/lean/README.md#L1061) applied it to joint observations and wall traces. A [Lean comparison](https://github.com/keithadler/rule30/blob/2101332f32f8481d59f3adaf90adef091b252929/mass/PackingCredit.lean) verifies that the official result improves the research branch’s 1.1N estimate.

The [palindrome criterion for imbalance](https://ii.uni.wroc.pl/~aje/WordEq2017/papers/Lothaire_Algebraic.pdf#page=53) is classical. See [the balance notes](https://github.com/keithadler/rule30/blob/2101332f32f8481d59f3adaf90adef091b252929/mass/BALANCE.md#prior-work-and-attribution) for related Rule 30 results by Gareth Herbert, Troy Lowry, Mateo Molina and collaborators. The research branch applies these ideas to finite B35 deadlines and gap frequencies. Mass divergence remains open.

## Counting survivors

Suppose one finite seed survives forever in B35. [Endpoint.trillion](../mass/PairCount.lean) gives an infinite sequence of widths spaced 16 bits apart. If the original seed has width n, the first selected width lies between **n + 16,942 and n + 16,956**. At each width, the proof identifies a common prefix, a later reset row on the original orbit and a time D to reach it. These may vary with the width.

Each reset gap lasts 6 or 10 ticks. For example, there are two histories of length 16, namely (6,10) and (10,6). Counting by the last gap gives **C(D) = C(D − 6) + C(D − 10)**, with C(0) = 1 and negative inputs contributing zero.

| Ticks to the common row | Legal histories |
| ---: | ---: |
| 332 | 1,554,605,830,999 |
| 334 | 1,855,981,224,357 |
| 336 | 2,215,779,055,205 |
| 338 | 2,645,328,527,998 |
| 340 | 3,158,150,020,168 |

At every selected width, the shortest depth gives a lower bound of **1,554,605,830,999 permanent seeds**. The hard part is proving that **every** history can occur under the assumption of infinite survival. The proof reconstructs each history backwards in two stages, allowing a gap to cross the join. The history and final row uniquely determine the initial seed. This gives the matching upper bound in [Endpoint.maximal](../mass/EndpointTotal.lean).

The [earlier bound](../mass/EndpointTotal.lean) gave at least 185,431,544,730 survivors merging after 308–316 ticks. The longer reconstruction preserves 135 additional leading bits by using separate certificates for the two possible leading patterns and five possible reset times.

[Endpoint.pair_iff](../mass/PairTest.lean) allows two successive 158-tick histories to be chosen independently. It suffices to find one absent ordered pair for each leading pattern and residue class at arbitrarily large widths. The pair can depend on the width. [Proof and limits](../mass/README.md#two-successive-histories)

[Endpoint.mass_iff](../mass/EndpointTest.lean) gives a separate 158-tick test for initial mass divergence. It requires exclusions at arbitrarily large scales for both leading patterns and all 16 residue classes. A single missing history at one width would leave this open.

[Counting proof](../mass/ResetCount.lean) · [Reconstruction details](../mass/README.md#what-one-permanent-seed-would-imply)

## How long must a recurrence test run?

**The test must reach the fixed leading bits.** For either selected 100-bit head and every allowed 80-bit suffix, Lean constructs finite histories that avoid a chosen double gap, either 6,6 or 10,10, after tick 98. The construction works through all the freely chosen low bits.

At highest live bit index n ≥ 200, the four-index test therefore needs **more than n − 99 observations**. At n = 265, for example, the first 166 observations cannot settle the test. For n ≥ 693 the [stronger bound](../mass/EntryProof.lean) is **H ≥ n − 90**. The last index tested is n + 6. Even after reading two bits of its fixed head, a candidate there can still pass both tests. The construction uses seven traces to cover 325 spatial residues. The head can depend on the index. No single candidate is claimed to survive indefinitely.

[Construction and proof](../mass/FreePrefix.lean) · [Chain horizon bounds](../mass/RECURRENCE.md#how-long-the-tests-must-run)

The [four-row test](../mass/SquareScreen.lean) excludes a specific synchronized pattern through starting index **317** by observation 232. [A first row at 317](../mass/ChainRange.lean) passes 231 observations. The broader search with unrestricted mixed histories starts at **273**. [Shared-orbit results](../mass/README.md#when-synchronized-chains-must-break)

### When two rows can merge

Take two B35 rows x and z that first differ at bit r, counting from zero. Give x an eight-tick head start. If the rows become identical after d more ticks, how small can d be?

**Avoiding consecutive six-tick gaps delays a possible merge by at least 12 ticks.** In one orientation the extra delay is at least 20 ticks. These are necessary conditions, and the proofs use only finite observations.

| Conditions | Earliest tick allowed by the bound |
| --- | ---: |
| Both rows survive the test horizon | d ≥ r − 1 |
| Both also avoid 6,6 in the tested portion | d ≥ r + 11 |
| Both avoid 6,6 and x has a zero observation at tick r | d ≥ r + 19 |

The table uses r ≥ 104 and a horizon of at least r + 35 observations. The avoidance test checks each reset t ≥ 98 with t + 16 below the horizon. For example, at r = 104, the three lower bounds are 103, 115 and 123. A merge at d = r − 1 forces x to have three consecutive six-tick gaps starting at r − 6, while z starts with a ten-tick gap there.

At **all four final split positions** (100, 102, 104 and 106), even the weaker condition that x alone avoids 6,6 in the tested portion forces d ≥ r + 1.

[Exact hypotheses and proof outline](../mass/RECURRENCE.md#eight-tick-merge-bounds) · [Baseline proof](../mass/ChainCut.lean) · [Delay proof](../mass/ReverseCut.lean)

A later merge or a pair that never merges can still satisfy these bounds. **All-four recurrence and initial mass divergence remain open.**

### Reset triples recur in pairs

For **any** finite seed that survives forever in the one-sided B35 model, at least one of these two pairs must recur arbitrarily late on the same orbit.

| If this double recurs | Both of these triples recur |
| --- | --- |
| 6,6 | (10,6,6) and (6,6,10) |
| 10,10 | (6,10,10) and (10,10,6) |

The number of recurring triples among these four must be two or four. **Whether all four must recur remains open.** Lean reduces that question to two finite tests that must succeed at arbitrarily large scales. One test needs only four nearby indices per parity, two leading patterns and one fixed suffix.

[Proof guide](../mass/RECURRENCE.md) · [Lean theorems](../mass/FourTriples.lean)

### Tighter bounds on where matching histories must occur

Every infinite survivor would force chains of paired rows with the same leading and trailing patterns. [SparseChain.lean](../mass/SparseChain.lean) bounds the separation of their highest live bit indices by counting how much time each legal block consumes. For a chain of 17 pairs, the bound drops from 335,544,320 to 6,472,120. It falls to 74,480 if 6,6 eventually disappears, or 476,440 if 10,10 eventually disappears.

These bounds are conditional on infinite survival. Proving that the required chains cannot exist at arbitrarily large scales remains open. [Chain tests and calculations](../mass/RECURRENCE.md#tighter-chain-tests) · [Excluded mixed schedules](../mass/README.md#which-mixed-schedules-fail)

### What a counterexample would have to do

The search for an infinite B35 survivor now starts at [highest live bit index **273**](../mass/Frontier273.lean) among two selected leading patterns with a fixed suffix and extra predecessor conditions. The [finite check](../mass/Screen272.lean) rules out these heads and the fixed suffix at indices 233 through 272 by observation 192. [A seed at index 272](../mass/Sharp272.lean) passes 191, so the uniform deadline is sharp.

Every such infinite survivor would have to show **both directions of change** between the first and third gaps in a run of three consecutive reset gaps. From any starting time, both rows below must occur again.

| First gap → third gap | Possible triples |
| --- | --- |
| 6 → 10 | (6,6,10) or (6,10,10) |
| 10 → 6 | (10,10,6) or (10,6,6) |

[Directed recurrence and counterexample theorem](../mass/DirectedTriple.lean) · [Bounds and proof guide](../mass/README.md#both-directions-of-change)

For these two heads, a run of six-step gaps from tick 74 up to the head boundary q must fail by observation **q + 19**. The bound is sharp at q = 20,947. [Uniform proof](../mass/HeadUniform.lean) · [Sharp example](../mass/HeadSharp.lean)

### Mixed histories must contain both repeats and switches

In B35, a reset is a zero in the observed trace. Consecutive resets are separated by 6 or 10 ticks. **Any seed that survives forever must repeatedly exhibit both an equal pair of gaps** (6,6 or 10,10) **and an unequal pair** (6,10 or 10,6).

There is a finite test too. For example, a seed with highest bit index 233 that survives 9,719 observations must begin an unequal pair in ticks 5,163–9,536 and an equal pair in ticks 5,163–9,707. The two pairs can overlap.

The proof uses a spatial consequence of strict alternation. Repeating 6,10 or 10,6 forces bits 325 positions apart to agree inside a growing strip of the row. All 16 possible late outer bands break that agreement. [General bounds](../mass/README.md#mixed-reset-histories) · [Spatial proof](../mass/MixedClock.lean) · [Finite window theorem](../mass/GapPairs.lean)

### A sharp deadline for infinitely many seeds

For every odd highest live bit index **k ≥ 1283**, there is a seed in a specified family that passes **k − 180** observations. Every seed in this family fails by **k − 174**. So the waiting time grows without bound, but only **six** further observations are ever needed after the first k − 180.

The six is sharp. At **k = 1357**, a seed passes 1,182 observations and fails on observation 1,183. [Existence and deadline](../mass/RepeatDeadline.lean) · [Sharp example](../mass/SharpSix.lean)

The family has fixed outer bits and a trace repeating `011111` from time 74 through time k − 181. An **84-bit repeating block** makes the infinite proof possible. Each 84-step update removes a block and transforms the remaining state. Lean checks **241 table entries across 42 odd residue classes**, then induction handles every block count. [Block identity](../mass/Repeat84.lean) · [Finite tables](../mass/RepeatCheck.lean) · [Proof guide](../mass/SIX_STEP.md)

### A constraint on any six-step run

At an even reset time, suppose the next n observations follow `011111` repeatedly, with n odd and at least 85. Surviving n + 8 observations from that reset requires a live bit in positions n through n + 7 of the reset row. This result needs no fixed suffix. [General bound and sharp example](../mass/ResetDeadline.lean)

### Two leading patterns and 13 predecessor checks

The original reduction proves that initial mass divergence fails **if and only if** a seed that survives forever exists among a restricted set. Its highest bit index is at least 233, its first 100 bits match one of two patterns, and its last 80 bits are fixed. It must also fail all 13 candidate checks for a matching row eight bits shorter.

[Equivalence](../mass/PhaseWitness.lean) · [Full conditions](../mass/PhaseResidual.lean) · [Exact predecessor search](../mass/PhaseLinks.lean)

For these two heads and the fixed suffix, the mixed-history test applies much earlier. If a candidate with highest live bit index k survives k + 78 observations, both an equal and an unequal pair of gaps must start between ticks 74 and k + 66 inclusive. [Early bound](../mass/EarlyMixed.lean)

**What remains open** is whether any such seed survives forever. The six-step deadline applies to the specified family. More complicated mixed histories remain possible. [Further results and open questions](../mass/README.md)

## More results and experiments

- [Period 2](../lean/TrapEntry.lean) and [left reconstruction](../lean/LeftTrap.lean) locate a live cell 110 to 140 places left of center under the T35 alternating-center assumptions. At an event the interval narrows to 120 through 130. Run `cd lean && lake build TrapEntry`.
- [Repetition bounds](../lean/Repeat.lean) concern the two columns beside the center. [Mass thresholds and minimum failures](../mass/README.md) include exact bounds for budgets 25, 36 and 43.
- [Research log](../LOG.md) · [Experiment instructions](../REPRODUCE.md) · [Prize requirements](../PRIZE_REQUIREMENTS.md) · [Contributors](../CONTRIBUTORS.md) · [Seed gap repository](https://github.com/keithadler/rule30-seed-gap)
