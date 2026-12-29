# Testing departures inside the row

[Frequent tens and the 448-entry test](FREQUENT-TENS.md) excludes doubling runs of ten-step gaps with arbitrarily chosen mixed intervals of bounded relative duration. Mass divergence remains open.

**Mass divergence remains open.** We can now check each departure using a table of 448 ten-bit words. We also have a bound on the number of completed ten-step gaps required at every horizon. The missing argument must rule out orbits that keep matching the table while producing tens fast enough.

## A failure bound for sparse mixed histories

Start with any nonzero finite reset row Y in the one-sided B35 model. Let W = floor(log₂ Y) + 20 and let n count ten-step gaps whose closing reset is among the first H observations. [InteriorRate.rate_at](InteriorRate.lean) proves that survival requires

    15ⁿ (W + H) ≤ 28ⁿ (2W).

Thus one horizon violating this inequality suffices for failure, even if the proposed schedule has infinitely many tens. The sharper integer version sets H₀ = W and Hᵢ₊₁ = floor((28 Hᵢ + 13 W) / 15). With at most n completed tens, survival implies H ≤ Hₙ.

The proof uses [WaveGeneral.forced](WaveGeneral.lean) and the consecutive-event count in [HeaderChain](HeaderChain.lean). For the earlier [second-ten cutoff](MIXED-TENS.md), [WaveDeadline.third_bound](WaveDeadline.lean) improves the sufficient observation count for a third ten to floor((41r + 2314) / 15) + 1.

## An exact periodic test

At a reset, k is the first low-to-high bit index where the row differs from the repeated 84-bit wave. A pass requires k to be a positive multiple of six. Read bits k through k + 9 as a ten-bit integer, with bit k least significant. The required integer is the entry for k modulo 2,688 in [the table](tile_codes.csv). For example, the word 0x237 can pass only at k ≡ 84 modulo 2,688.

[TileShort.compact](TileShort.lean) proves equivalence to the [inverse trace test](DRIFT.md), including k < 84. [TileSharp](TileSharp.lean) proves that 0x237 identifies this residue uniquely and that any period preserving legal positions is divisible by 2,688. The **required words** are periodic. The theorem makes no periodicity assumption about the actual departure sequence.

[TileCode](TileCode.lean) verifies one 32-block return for each of 14 positions within a block. [TileReturn](TileReturn.lean) and [TileTest](TileTest.lean) propagate those returns to arbitrary widths. For k = 84(m + 1) + r with 0 ≤ r < 84 and a passing row, [TileLift](TileLift.lean) reduces a further d observations to m modulo 32·2ᵈ and the lowest r + 10 + d bits above the initial m + 1 blocks. This also determines the low 6 + d bits of the next reset row.

Run `python3 verify_tile_codes.py > tile_codes.csv` in this directory to reproduce the table. The Python check evolves Rule 30 directly for departures 6 through 5,376 in steps of six. It finds 375 distinct words among the 448 entries. Lean proves the test and minimal period independently of the CSV.

## Why the header cannot finish the proof

[WavePullback](WavePullback.lean) traces a matching wave segment backward through Rule 30. A backward tick moves its lower end up 14 positions and reduces its length by 13. For any nonzero seed, L = floor(log₂ Y), and 14t > L, the departure at age t satisfies

    15k ≤ 13(L + t) + 197.

This holds even after failure. The distance below the top grows without bound. In the two-header test, [WaveAge.redundant](WaveAge.lean) proves the extra [header rejection](HEADER-BARRIER.md) gives exactly the same walk from tick 96.

[InteriorShadow](InteriorShadow.lean) shows that at sufficiently late age a, we can rewind floor((a − 41416) / 15) ticks, erase the top 5,500 bits of that earlier row, and replay those ticks. The departure and the pass decision are unchanged. For a framed seed, the stronger window theorem permits arbitrary replacement of the header at time t when 14t ≥ r + 49. All decisions h ticks later agree whenever 14h + 85 ≤ r + t.

[InteriorOrbit.late_iff](InteriorOrbit.lean) proves mass divergence equivalent to arbitrarily late failures of this replay test on every nonzero seed. For this statement the jumps continue even after a failed test. A tail of consecutive passes would give a new immortal reset seed. A finite table does not give a finite state space because each jump still evolves the full row.

## Credits and verification

The parallel Formalize session supplied WavePullback, WaveAge, WaveDeadline and WaveGeneral. This branch adds the periodic table, its minimality proof, the extension to longer forecasts, the replay results and the count inequality. The proofs build on [Repeat84](Repeat84.lean), [WaveReturn](WaveReturn.lean), and the [PrizeKit B35 bridge](https://github.com/WolframInstitute/Rule30PrizeKit/blob/d21a0ec7e678d5018ce13e6acfb89831801dac7b/lean/Ruliology/CellularAutomata/Rule30ZeroCoastBridge.lean). See [prior work and attribution](GROWTH.md#prior-work-and-attribution) and [earlier counting results](COUNTING.md#credit-and-verification). Run `sh mass/check.sh /path/to/Rule30PrizeKit` from the repository root.
