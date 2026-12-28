# B35 mass divergence

This directory uses the official [ZeroCoastBridge](https://github.com/WolframInstitute/Rule30PrizeKit/blob/d21a0ec7e678d5018ce13e6acfb89831801dac7b/lean/Ruliology/CellularAutomata/Rule30ZeroCoastBridge.lean)
and [PackedReconstruction](https://github.com/WolframInstitute/Rule30PrizeKit/blob/d21a0ec7e678d5018ce13e6acfb89831801dac7b/lean/Ruliology/CellularAutomata/Rule30PackedReconstruction.lean)
directly. These are local extensions. They assume the full B35 trace test,
including consecutive gaps of 3. No T35 membership or eastern realization
is required. The general conjecture remains open.

## What was proved

For a horizon H, the official test reads H bits starting at time 0.
Mass counts ones in the initial seed y. The Lean predicate NoMass M H
means every seed with at most M ones fails this test. MassDiverges asks
for such a horizon for every M.

[MassFrontier.lean](MassFrontier.lean) proves two sharp thresholds.

| Budget | First impossible H | Seed surviving H−1 |
|---:|---:|---:|
| 25 | 72 | 23076976390946193750 |
| 36 | 100 | 41648100009900511353597886806 |

The packed computation gives the exact population of the low H bits
of any seed from its H trace bits (exact_weight). The official generator
enumerates accepted words. The equivalence check_iff makes the finite
test valid for arbitrary natural seeds, including those wider than H.
The 100-step proof splits the first four gap choices to reduce memory.
Both upper bounds and both witnesses are checked by the Lean kernel.

[Leader.lean](Leader.lean) gives two equivalent criteria for MassDiverges.

* At arbitrarily late horizons, the smallest number among minimum-mass
  survivors fails the very next observation (mass_iff_exits).
* At arbitrarily late horizons, some minimum-mass survivor fails the very
  next observation (mass_iff_any_min). This version incorporates the idea
  from the parallel Formalize chat.

The quantitative step is raise_by_count. Suppose NoMass m k is known.
Take the list of canonical survivors of mass m+1 at k. If its length is
N, then N distinct observation steps in [k,H) at which a lightest seed
dies imply NoMass (m+1) H. Otherwise a seed of mass at most m+1 would
still survive at H. Each death would have consumed a different member
of the original list, leaving no room for that survivor. The official
noMass_prefix_box ensures no higher seed bits escape the list.

**Remaining step.** Show such deaths occur arbitrarily late. Finite checks
alone do not rule out stabilization. No uniform density estimate is assumed.

## Reproduction

From the private repo root, using Lean 4.35.0 and an existing clone of
WolframInstitute/Rule30PrizeKit at d21a0ec7e678d5018ce13e6acfb89831801dac7b, run

```sh
sh mass/check.sh /path/to/Rule30PrizeKit
python3 mass/frontier.py 100
```

The Python experiment enumerates reset times and reconstructs the row.
It checks leader retention by forward evolution. It reports changes only.
At horizon 1 it initializes the leader. Through 100 it records 56 changes,
19 with unchanged minimum mass. These counts are experimental.

## Counting simultaneous failures

[Rescue.lean](Rescue.lean) uses the official trace-bit flip law. A lightest
seed at horizon h has no bits above index h−1. If it fails at h+1, adding
2^h keeps the first h observations and flips exactly the next observation.
The B35 language always has a continuation, so the new seed passes and
costs exactly one extra live bit.

Write μ(h) for minimum initial mass among seeds surviving h observations.
It can rise only by one, precisely when every lightest seed fails together.
Equivalently, at least one new minimum at h+1 uses bit h. The number of
simultaneous failures through horizon H equals μ(H), starting from μ(0)=0.
There are exactly 26 through 72 and 37 through 100. These count changes of
mass, whereas the 56 leader changes above also include tie changes.

At every odd h a failing seed exists with mass at most μ(h)+1 (odd_near).
The extra bit may be outside the first h bits. This fact cannot be read
as a failure of a minimum seed. Arbitrarily late simultaneous failures
are equivalent to MassDiverges (simultaneous_iff) and remain open.

## How sparse can later rows be?

[Density.lean](Density.lean) uses an empty-band argument from the Formalize
chat. Consider a seed surviving through s + 6^n + 1 observations. Among
the 6^n times starting at s, at most 2^r · 5^n rows have at most 1+r live
bits in their first 3 · 6^n positions (finite_rows). This also bounds
the number with that few live bits in the entire row. The fraction is at
most 2^r · (5/6)^n, tending to zero for each fixed r.

The proof pairs blocks 0 and 4, then 1 and 5, among six equal subintervals.
An empty band above a nonzero prefix cannot occur on both sides of a pair.
The top bit of the prefix moves into the band before more distant bits
can interfere. At least two subintervals therefore gain a bit at the wider
scale. Induction gives the factor five per scale.

For resets with 100 observations remaining, low_returns starts at mass 37.
In 34 · 6^n ticks, at most 34 · 2^r · 5^n such resets have mass at most
37+r in the first 102 · 6^n bits. The theorem ready_often supplies a reset
within ten ticks given enough lookahead.

These bounds apply to later rows. A finite initial seed can grow, so they
do not rule out a permanent minimum. Formalize also identified the limit
of using only the edge. While the top bit stays below a band's upper end,
emptiness of that band just tests whether the top bit reached its lower end.

## When deleting the extra cell works

[Drop.lean](Drop.lean) uses a zero-based time h. A seed surviving h
observations has been tested at times 0 through h−1. Let μ(h) be
the least mass among those seeds.

For h ≥ 6 take a seed y below 2^(h+1), with bit h set, surviving h+1
observations. Remove its top bit to obtain x. The first h observations
agree, and the next observation flips. The B35 acceptance rule permits
both choices exactly when the observation at h−6 was zero. Thus if
that earlier observation was one, x fails on observation h+1. If y
has mass at most μ(h)+1, x has exactly mass μ(h) (direct).

The theorem signal_iff also permits a test using only the new horizon.
There is an exact-minimum failure at h if and only if some surviving y
as above has bit h set, a one at trace time h−6, and weight at most
μ(h+1)+1. If the minimum rose, every old minimum failed and the
particular x need not be one of them. If the minimum stayed fixed,
x itself is the required failure. Existence at arbitrarily large h
remains open (signals_iff_mass).

[Plateau.lean](Plateau.lean) and [Exact.lean](Exact.lean) check all
weight-at-most-38 survivors at 102 observations. They also cover seeds
with arbitrary higher bits, since removing an occupied higher bit would
undercut the minimum. The certified survivors remaining at horizons
102 through 111 number 8, 5, 2, 2, 2, 2, 1, 1, 1, 0 respectively.

[Examples.lean](Examples.lean) distinguishes h=105 from h=107.
At 105, the minimum is 38 but the lightest failure has weight 39.
At 107, removing bit 107 from a passing 39-bit seed yields a failing
38-bit seed. The other minimum survives. This refutes the proposed
strengthening to every odd horizon and leaves the unbounded question open.

[EarlyExit.lean](EarlyExit.lean) integrates the Formalize chat's
prefix search, split here into smaller kernel checks. It proves exact
rejection thresholds of 120 for weight 42 and 123 for weight 43, and
sharp separation of 96 between minimum 120-observation windows.
Consequently, exactly 44 transitions through horizon 123 lose every
minimum at once. These results use the same official B35 definitions.

## Independent enumeration

Run from the repository root with a C++17 compiler and Python 3.10 or later.

```sh
c++ -std=c++17 -O3 mass/signals.cpp -o /tmp/rule30-signals
/tmp/rule30-signals 200 > /tmp/rule30-signals.csv
cmp /tmp/rule30-signals.csv mass/signals200.csv
python3 mass/verify_signals.py /tmp/rule30-signals.csv
```

[signals200.csv](signals200.csv) records computational results. Row H counts
failures from H−1 to H. The C++ traversal generates B35 words and recovers
initial bits by antidiagonal XOR scans. It counts high-bit extensions at
forced observations and checks consistency with the change in the minimum
and number of ties. Python independently extends actual seeds by both
possible high bits and tests by forward evolution through H=110. It also
checks every displayed witness through H=200. A witness alone gives an
upper bound on the minimum.

Through 200 observations the experiment found 137 transitions with
at least one minimum failing, including 67 simultaneous losses. At H=200
there were 39,297,373 distinct accepted traces and one minimum seed of
weight 67. This data does not prove an infinite sequence of failures.

## From six-step signals to adjacent repairs

[SwitchRepair.lean](SwitchRepair.lean) proves `adjacent_iff_signals` and
`adjacent_iff_mass`. The remaining sufficient and necessary claim is
`AdjacentEscape`. For all sufficiently large widths k, take any parent x
meeting all of the following conditions.

* Its exact k-bit expansion starts with 10 and ends in hex 8156.
* It passes D observations for some D ≥ k and fails at tick D (horizon D+1).
* If k < D, tick k−6 reads zero. If k is even, the diagonal parity below
  matches the parent's reading at k+1.

Show that x + 2^k eventually fails. The deadline may depend on x.
This is open. The reduction selects a particular orbit if a permanent
survivor exists. It does not assert that every survivor has this shape.

### Why this family suffices

1. [Parity.lean](Parity.lean) uses the official
   [Rule30ConeTip.diag](https://github.com/WolframInstitute/Rule30PrizeKit/blob/d21a0ec7e678d5018ce13e6acfb89831801dac7b/lean/Ruliology/CellularAutomata/Rule30ConeTip.lean).
   XOR the negated bits at positions k−1−t in row t for 0 ≤ t < k.
   The complement of this parity is the difference (XOR) of the two
   readings at k+1. For an earlier repair the six-back test and parity
   together characterize survival through k+2. A repair at the first
   rejection itself always passes k+1. For odd k = D the filter stops there.
2. [Returns.lean](Returns.lean) starts six ticks after a reset. A permanent
   row must follow one of two rules at each free choice.

   | Residue | Next trace block | Advance |
   |---|---|---|
   | 22 mod 64 | 011111 | 6 |
   | 549 mod 1024 | 1111011111 | 10 |

   A constant sequence of choices would equate a finite row and its later
   iterate by trace injectivity. The outermost live bit moves outward,
   contradicting equality. Thus the transition from short to long occurs
   arbitrarily late. Those 16 observations fix the row modulo 65536 to
   33110. The theorem `unbounded_delays` also shows that prescribing any
   fixed finite past trace and this residue still permits any finite
   number of returns, with the seed allowed to vary.
3. [Adjacent.lean](Adjacent.lean) chooses a permanent orbit with odd top
   index if possible. At late resets the leading bits are 110. Deleting
   the top bit gives a parent that must eventually fail, by either a
   forced odd observation or the choice of orbit. The short-to-long
   transition is itself a reset, so the residue is retained on deletion.
   This gives `late_repair`.

The Formalize chat supplied ForcedGrowth, TwoBits, RepairTransfer and
Adjacent. This version of Adjacent exposes the actual reset row in
`at_reset_row`. Formalize's free-fork window motivated the return analysis.
The general filtered transfer result uses the certified NoMass 43 123
base. The adjacent reduction is independent of that numerical bound.

### Finite audit

Run `python3 mass/repairs.py 123`. Among 23,320 accepted parents of exact
width 123 there were 50,279 positions from width through first rejection.
26,491 passed the first tick and 21,436 remained eligible. In 1,108
cases an earlier repair outlasted its parent. The restricted adjacent
family contained 2,328 candidates, all rejected by horizon 138.
The counts are experimental. Lean separately verifies the extremal
example in `delay123`, including survival at 137 and rejection at 138.
