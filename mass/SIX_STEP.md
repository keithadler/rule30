# Sharp termination deadlines for six-step Rule 30 clocks

The general odd case and initial mass divergence remain open. This part of the project proves sharp width-dependent deadlines for a specific infinite family and a necessary condition for arbitrary survivors at resets. The statements concern the one-sided B35 model. No claim of priority is made.

The 84-bit period for repeated six-tick gaps appears in [Krzysztof Woś and Gemini’s PrizeKit work](https://github.com/WolframInstitute/Rule30PrizeKit/blob/d21a0ec7e678d5018ce13e6acfb89831801dac7b/lean/Ruliology/CellularAutomata/Rule30PeriodTwoQuintupleExclusions.lean#L53). The result here concerns the sharp deadline for the family below. [Related work](../docs/RESULTS.md#prior-work-and-scope)

## What terminates

The index k is the zero-based highest live bit. In the previously constructed unmatched family the top 100 bits equal PhaseCone.h. Then come 81 zero bits, followed by n = k−180 low bits. Those low bits give the fixed 80-bit code and the observed trace from time 74 through time n−1 follows the six-tick reset clock, repeating 011111 starting at time 74.

* Repeat84.unmatched_deadline and Repeat84.realized prove that at every odd k ≥ 1283 this family exists, has no matching predecessor, passes n observations, and fails by n+6. This covers the specified clock construction. The same top and bottom alone do not imply the clock.
* Repeat84.six_sharp proves that a member at k = 1357 survives 1182 observations and fails at 1183. Six is the smallest uniform allowance after n for this family.
* Repeat84.deadline only needs six zero bits immediately after the n low bits. It holds for every odd n ≥ 1103 with the prescribed clock and code. Higher bits are arbitrary.

## A restriction at every reset

Repeat84.reset_forced removes the fixed code hypothesis. At any even reset time, if the next n observations follow 011111 repeatedly for odd n ≥ 85, surviving n+8 observations from the reset requires a live bit in positions n through n+7 of the row at that reset. Repeat84.eight_sharp gives a truncated 177-bit example surviving 184 observations and failing at 185.

Repeat84.must_switch applies this to arbitrary nonzero finite seeds with odd top index j. At reset time 2t with j+2t ≥ 83, survival through j+4t+10 observations forces a departure from the six-tick pattern before offset j+2t+2. This still permits mixed six- and ten-tick histories.

## How Lean checks infinitely many lengths

Repeat84.lean proves two exact update identities. After an initial 74 steps the constructed seed has a repeated 84-bit block. Updating 84 times removes one block and updates the remaining bits with a fixed function. RepeatClock.lean identifies the low bits of any row with the stated trace by the official trace bijection.

RepeatCheck.lean and ShortRun.lean check finite sets closed under the update, one set for each of the 42 odd residues modulo 84. There are 241 entries for the coded family and 564 for the general six-tick test. The kernel verifies the initial states, closure and finite survival bounds. Induction on the number of blocks supplies the unbounded result. No external enumeration is trusted.

## Reproduction

Follow the [build instructions](../README.md#verify-the-proofs). The [audit](RepeatAudit.lean) checks both entry counts and reports theorem dependencies.
