# Six histories and the fifth ten-step gap

**Mass divergence remains open.** [SixMerge.fifth_iff](FifthGap.lean) reduces it to excluding a common continuation of six prescribed histories on a sequence of widths. [SixMerge.fifth_floor](FifthFloor.lean) gives a lower bound on how long any successful exclusion must run.

The model is the PrizeKit’s [one-sided B35 test](https://github.com/WolframInstitute/Rule30PrizeKit/blob/d21a0ec7e678d5018ce13e6acfb89831801dac7b/lean/Ruliology/CellularAutomata/Rule30ZeroCoastBridge.lean). A gap is the time between successive resets. The allowed lengths are 6 and 10. A horizon H reads ticks 0 through H−1. The variable q counts the bits below a fixed 1,935-bit leading pattern, so the starting row has width q + 1,935. Its top 1,800 bits are b. See [earlier work and scope](https://github.com/keithadler/rule30/blob/a4524d7035711789732d98217c55adb6f67d718c/docs/RESULTS.md#prior-work-and-scope).

## From an interval to six explicit traces

If a permanent seed exists, inverse reconstruction gives other permanent seeds with the following histories. The original seed need not itself follow one of them.

| Ticks | Reset gaps | Choices |
| --- | --- | ---: |
| 0–155 | 26 copies of 6 | 1 |
| 156–165 | 10 | 1 |
| 166–181 | (10, 6) or (6, 10) | 2 |
| 182–207 | (10, 10, 6), (10, 6, 10) or (6, 10, 10) | 3 |

The first ten-step gap starts exactly at 156. The second starts at 166 or 172. The third and fourth start at (182, 192), (182, 198) or (188, 198).

[JointThird.six](JointSix.lean) gives both prefixes for each of the three endings. Within each pair the rows differ at tick 176 and coincide at 177. The last two endings merge at tick 193 and the first joins them at tick 203, by [JointThird.merge](JointThird.lean). All six reach the same reset row U at tick 208. The proofs use the same U at a given width. Six separate survivors at unrelated endpoints would not suffice.

## Exact remaining test

For every b in [Endpoint.tips](EndpointPhase.lean) and every residue p from 0 through 15, find arbitrarily large natural numbers m and a finite horizon H. Define

    S = 84 · (2^85 · (m + 1) + 1)
    q = S + 56 + ((p + 4) mod 16) − 208.

Here q mod 16 = p. [SixMerge.Six](SixMerge.lean) requires the six locked starting rows to reach U with the traces above. Since 208 is divisible by 16, U retains the same leading pattern with q + 208 bits below it. If U follows the six-step clock for its first S observations, [after_four](FifthGap.lean) excludes survival through S + 85, even with arbitrary legal choices after S.

This leaves a first ten-step gap in U, the fifth overall, starting at a relative reset j with **j + 6 < S**. The preceding observations agree with the six-step clock through j + 5. The required test excludes every such U through H observations from U. The horizon can depend on the width. Proving that such tests succeed arbitrarily late is precisely the open direction of [fifth_iff](FifthGap.lean).

## Why short tests fail

At every q ≥ 3,153 and either b, [SixMerge.witness](FifthFloor.lean) constructs a common continuation surviving q − 208 observations with the fifth gap at relative tick 2,934 (absolute tick 3,142). This meets any cutoff S > 2,940, including all the selected cutoffs. Thus **H > q − 208** is necessary, or more than q total observations from the original six rows. This lower bound does not assert that the next observation suffices.

The construction changes the low 2,726 bits while preserving all higher bits. [SixMerge.splice](SixMerge.lean) proves the six variants still reach the same row at 208, and [SixMerge.plant](SixFloor.lean) allows any further observation word fitting after the initial 3,142 observations and before the fixed head.

There is a separate limitation for the stronger test [JointThird.Joint](JointThird.lean), which requires all legal 182-tick histories at each of the three intermediate rows. [FreeEndpoint.complete](EndpointFreedom.lean) proves that, at a certified 4,460-bit endpoint pattern, every observation word of length at most 232 has a unique ancestor with the stated head, independently of the lower endpoint bits. [JointThird.arbitrary_tail](JointBarrier.lean) realizes any legal continuation of length at most q − 2,317 for the stronger test when q ≥ 2,549. Neither result gives indefinite survival.

## Sharp deadlines for restricted continuations

* [FirstTen.by_residue](TenUniform.lean) treats the first ten at 156 followed by the six-step clock from 166 through q−1. For q ≥ 2,522, failure occurs by q + 17 except for one head and one residue of q modulo 84. The uniform bound q + 27 is [attained](TenSharp.lean) for every q = 170,275 + 344,064a with a ≥ 0.
* [Paired.deadline](PairedDeadline.lean) treats the two possible second gaps. Write A = 84 · 2^104 · (m + 1). For A + 340 ≤ q ≤ A + 355, the adjacent case follows sixes from 176 through A + 327 and the separated case from 182 through A + 321. Either condition implies failure by A + 364. At q = A + 352 the [two examples](PairedSharp.lean) merge at 177 and both survive A + 363 observations.

## Verification and credits

Run the [standard check](check.sh) against the pinned PrizeKit. From this directory, `python3 check_mixed.py` independently regenerates seven certificates and checks the tile constants. [MixedAudit.lean](MixedAudit.lean) prints the axiom dependencies of the main results. The 4,096-step cycle in [TenCases.lean](TenCases.lean) is the slowest new check.

The Formalize session contributed the 4,220- and 4,460-bit band certificates, simultaneous rewinds, joint continuation proof and six-history construction. This branch combines those with the first-gap analysis, finite deadlines, synchronization, unrestricted endpoint reconstruction, fifth-gap test and horizon bounds.
