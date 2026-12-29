# When frequent ten-step gaps force a failed table check

[Switching between six and ten](SWITCHING.md) gives a Lean proof of table failure when at most log₂(2n) of the first n adjacent gap pairs repeat and n exceeds an explicit seed-dependent cutoff. Mass divergence remains open.

**Mass divergence remains open.** In the one-sided B35 model, a finite seed cannot keep passing the [448-entry test](INTERIOR.md) through the doubling schedules below. The proof allows arbitrary earlier gaps. It also allows the mixed parts of the schedule to grow without bound.

## A bound for every run

Let L = floor(log₂ X) for a nonzero seed X. If the table checks keep passing, **every** block of n immediate tens starting at elapsed tick t on the jump orbit satisfies

    350n ≤ 27t + 117L + 1750.

[TenRatio.arbitraryBlock](TenRatio.lean) locates a failed check within any attempted block violating this inequality, regardless of the preceding jumps. [TenCumulative.immediateFailure](TenCumulative.lean) gives the sharper test 350n > 27(L + t) + 222 when n ≥ 6 and L ≤ 3n. The constants come from [TenCorner](TenCorner.lean), which checks intermediate phases of the 20-step rewind.

## A cumulative condition for doubling runs

After an arbitrary prefix costing s − 6 ticks, prescribe runs of 1, 2, 4, 8, … immediate tens. Write B(j) for the total duration of the intervening words before the run of length 2ʲ, excluding the prefix and designated runs. There is no bound on individual words. If the actual departure positions follow the schedule and 80·2ʲ − 27·B(j) is unbounded above, [TenCumulative.unbounded](TenCumulative.lean) proves that table checks fail arbitrarily late. In particular, [TenRatio.subsequence](TenRatio.lean) proves that B(j) ≤ 2.9·2ʲ for infinitely many j suffices. For a specific j with 2ʲ ≥ 6, the test 27(L + s + B(j)) ≤ 80·2ʲ forces failure within that run.

## A family with explicit per-stage bounds

A digit a means a run of `a` six-step gaps followed by one ten-step gap. Digit 0 is an immediate ten. Begin with any finite list of digits. At stage j, starting at j = 0,

1. Take 2ʲ consecutive immediate tens.
2. Append any finite list of digits costing at most 2·2ʲ ticks in total. Each digit a costs 6a + 10 ticks.

The second part may change independently at every stage. For example, after 256 immediate tens one may use 16 digits independently chosen from 1, 2 and 3, then after 512 immediate tens choose another 32. In general this gives floor(2ʲ/16) choices of digit positions per stage, with three choices at each position. [DoublingMix](DoublingMix.lean) checks the allowed duration and counts both ten-step gaps and nonempty runs of sixes for this example.

Let L = floor(log₂ X) for the starting nonzero seed X. Let s be the cost of the initial list plus six. At any stage j satisfying

    2ʲ ≥ max(3L + 400, 2s),

[TenFilm.mixedDeadline](DoublingMix.lean) rules out realizing the schedule through that stage. If the actual departure positions follow the prescribed digits, [TenFilm.miss](BurstFailure.lean) forces a failed table test by the end of that stage, allowing a test at the closing reset. A row can instead depart at a different position, in which case it has left this family.

There is also a local test with no assumption on the earlier or later history. At age t, suppose the next n successive jumps all have first spatial mismatch k = 6. If n ≥ 3L + 400 and 2t ≤ 25n, at least one of those n jumps fails the table check. See [TenFilm.localMiss](BurstFailure.lean). The condition on k specifies an immediate ten attempt, not merely a repeated residue modulo 2,688.

## Why long runs fail

[TenFilm](TenFilm.lean) uses the official 155-column film to reconstruct a spatial interval from observations on the ten-step clock. [TenRewind](TenRewind.lean) checks 20 backward steps. The start of the interval moves outward 155 bits, its end moves outward 20 bits, and the same phase returns. Repeating the argument would put a live bit above the earlier row's highest live bit if the run were too long.

For a run of k **ticks** on that clock starting at t, put n = ceil((L + t)/175). If 20n ≤ t, then

    35k ≤ 27(L + t) + 4733.

[TenStretch](TenStretch.lean) handles earlier times as well. Put P(t) = max(2(L + 176), L + 176 + t). One run of immediate tens multiplies P by at most 62/35. A single jump with intervening sixes multiplies it by at most 28/15, using [the earlier six-step bound](WavePullback.lean).

For a continuation from t to u on a fixed seed, let b count positive digits and z count maximal nonempty strings of zero digits. For a continuation preserving the seed code, [InteriorRuns.grouped](InteriorRuns.lean) gives

    P(u) ≤ (28/15)ᵇ (62/35)ᶻ P(t).

Since z ≤ b + 1, the simpler bound is (62/35)(248/75)ᵇ P(t). [TenChanges](TenChanges.lean) applies it from the initial row. [TenBudget](TenBudget.lean) and [BurstBound](BurstBound.lean) apply it after an arbitrary coded prefix. [DoublingTens](DoublingTens.lean) also handles intervening lists costing up to 160 ticks at every stage.

[TenMargin](TenMargin.lean) reduces the offset in P from 176 to 20. [TenSlack](TenSlack.lean) and [TenInterior](TenInterior.lean) show why the older inequality cannot by itself establish universal failure. Even a final failed signature may satisfy the bound, and a hypothetical indefinitely passing fixed code would eventually have arbitrarily large slack.

## Why this does not settle the general case

[InteriorCode.anyHead](InteriorCode.lean) realizes every finite schedule, with arbitrary bits above its prescribed low portion. The seed may change as the schedule grows. [InteriorGrowth](InteriorGrowth.lean) proves that at most one extension of a given length preserves the seed code. All others increase it by at least 2ˢ. [InteriorLimit](InteriorLimit.lean) and [InteriorStop](InteriorStop.lean) give a finite next-digit search and a verified 100-bit example.

[BurstWalk](BurstWalk.lean) groups a run of immediate tens and the following positive digit into one round. Each round has a finite search bound. Its theorem `rounds_iff` says mass divergence is equivalent to every finite reset seed eventually failing this iteration. The current bounds still allow infinitely many successful rounds when the gap lengths change often enough.

## Credits and reproduction

The 155-column film is due to [Gareth Herbert with Claude and GPT](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261126-744811). We import [Rule30NineTenthsRing](https://github.com/WolframInstitute/Rule30PrizeKit/blob/d21a0ec7e678d5018ce13e6acfb89831801dac7b/lean/Ruliology/CellularAutomata/Rule30NineTenthsRing.lean) and use its column function directly. See also Herbert's [finite-window work](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261130-1571d3) and the [B35 credits](GROWTH.md#prior-work-and-attribution).

The parallel Formalize session supplied InteriorCode, InteriorGrowth, InteriorLimit, InteriorStop, InteriorRuns, TenCorner, TenMargin, TenSlack, TenInterior and TenCumulative. This branch adds the 20-step rewind, duration bounds, grouped search and doubling-family exclusions. Run `sh mass/check.sh /path/to/Rule30PrizeKit` from the repository root. The script checks the supplied revision against the tested commit and builds the film dependency.
