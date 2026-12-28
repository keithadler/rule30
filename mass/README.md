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
