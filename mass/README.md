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
