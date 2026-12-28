# B35 mass divergence

[Prior work and scope](../docs/RESULTS.md#prior-work-and-scope) · [Inverse histories up to 340 ticks](#two-successive-histories)

[Eight-tick merge bounds](RECURRENCE.md#eight-tick-merge-bounds) give a finite obstruction to early synchronization. The checked cases include the extra 12- and 20-tick delays when the double gap 6,6 is absent.

This directory uses the official [ZeroCoastBridge](https://github.com/WolframInstitute/Rule30PrizeKit/blob/d21a0ec7e678d5018ce13e6acfb89831801dac7b/lean/Ruliology/CellularAutomata/Rule30ZeroCoastBridge.lean)
and [PackedReconstruction](https://github.com/WolframInstitute/Rule30PrizeKit/blob/d21a0ec7e678d5018ce13e6acfb89831801dac7b/lean/Ruliology/CellularAutomata/Rule30PackedReconstruction.lean)
directly. These are local extensions. They assume the full B35 trace test,
including consecutive gaps of 3. No T35 membership or eastern realization
is required. The general conjecture remains open.

[Two successive histories](#two-successive-histories) · [Survivor multiplicity](#what-one-permanent-seed-would-imply) · [Counting reset histories](#short-chains-and-missing-histories) · [Public overview](../README.md)

## Current bounds

[Frontier273](Frontier273.lean) restricts a possible counterexample to highest live bit indices k ≥ 273 with the prescribed outer bits and predecessor conditions. [Screen272](Screen272.lean) excludes every history with these outer bits at 233 ≤ k ≤ 272 by observation 192. [A row at 272](Sharp272.lean) passes 191 observations. This sharp bound concerns survival alone.

For the four-index recurrence test, [EntryProof](EntryProof.lean) shows why reaching the leading bits is insufficient. For n ≥ 693 a successful test needs at least n − 90 observations. Success at arbitrarily large indices remains open.

## Mixed reset histories

[MixedClock.window](GapPairs.lean) applies to any nonzero finite seed y. Write k for the zero-based highest live bit index. For **every** starting tick s ≥ 5163, survival through k + 2s − 840 observations forces both rows of this table. The starting tick need not be a reset.

| Consecutive gap lengths | Required start tick j of a pair |
| --- | --- |
| 6,10 or 10,6 | s ≤ j < k + 2s − 1022 |
| 6,6 or 10,10 | s ≤ j < k + 2s − 851 |

Here j is the first of three successive reset times. The bounds concern the start of each pair. An infinite survivor would satisfy the test at every late starting tick. This rules out eventual strict alternation and eventual constant gaps. A history with frequent switches and repeated gaps can still pass.

### Earlier test for the two selected heads

[MixedClock.coded](EarlyMixed.lean) applies to a row of highest bit index k ≥ 137, one of the two representative heads and the fixed 80-bit suffix. The suffix forces a reset at tick 74. If the row passes k + 78 observations, both types of pair must start in [74, k + 67). This condition also applies to the restricted candidates in the mass-divergence reduction.

The proof checks that the low 17 bits of each of the eight possible 100-bit heads disagree with every phase of each spatial pattern. The set of heads stays closed under the moving edge update. This bypasses the usual wait for a general seed to reach a certified outer band.

### How a trace constrains a row

[MixedClock.lean](MixedClock.lean) takes a proposed repeating trace and checks a finite witness for two adjacent pairs of matching columns. Rule 30 determines the next spatial bit from these columns and the next time step. Induction extends the match across a triangular region, losing one time step per spatial step.

| Repeating reset gaps | Temporal period | Spatial shift | First compared bit | Upper bound on matching trace length at time t ≥ 5163 |
| --- | ---: | ---: | ---: | --- |
| 6 | 6 | 84 | 0 | < k + t − 1108 |
| 10 | 10 | 155 | 0 | < k + t − 1040 |
| 6,10 or 10,6 | 16 | 325 | 38 | < k + t − 869 |

The [outer 1200-bit certificate](Band1200.lean) places the high end of the row in a list of 16 possibilities. For shift 325, each possibility already disagrees at one of the first four comparisons, counting from the low end of that band. The spatial bounds apply to any nonzero seed. [GapPairs.lean](GapPairs.lean) uses B35 acceptance to turn them into the pair test above. These bounds are sufficient for the test. Their sharpness is unknown.

## Individual triple recurrence

[Proof guide and remaining cases](RECURRENCE.md) · [FourTriples.lean](FourTriples.lean) · [Screen264.lean](Screen264.lean) · [Frontier265.lean](Frontier265.lean)

At least two of the four mixed triples recur on every infinite B35 survivor. The two unresolved cases are eventual avoidance of 6,6 or of 10,10. The leading-pattern and suffix checks exclude index 272 and below in the reduced search. The bound of 181 observations over indices 233 through 264 is sharp.

## Six-step histories

[Sharp deadlines and the 84-bit reduction](SIX_STEP.md) cover an infinite family of unmatched seeds. The [two-pattern reduction](PhaseWitness.lean) describes the remaining survival question.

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

From the repository root, using Lean 4.35.0 and an existing clone of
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

## Mandatory adjacent repairs

[ForcedSwitch.lean](ForcedSwitch.lean) reduces the problem to the case
**D = k**. The parent survives k observations and fails on the very next
one. `ForcedAt k` requires the adjacent repair to survive forever, with
the same leading 10 and trailing 8156 conditions on the parent.

Assume y survives forever and put p = floor(log₂ y). For each k ≥ p+1921
of the same parity as p, `forced_at_read` proves

    observation of y at 2k−p−6 is one  ⇒  ForcedAt k.

Here is the construction.

1. Choose a reset of y at time t with p+t = k+d and d in {34,36,38,40,42}.
   Such a reset exists because the next five even ticks contain a zero.
2. Prepend d ticks ending at this same row. Begin with the two blocks
   0111111111 and 011111. Their concatenation has initial row residue
   33110 by the official trace bijection. Complete the remaining length
   using blocks of six and ten. The past has to be realized by a finite
   seed that meets the actual row at t.
3. [History44.lean](History44.lean) provides every prescribed 44-tick
   history at age ≥1921 for nonzero seeds. Use 44−d padding ticks first.
   Those two or more genuine forward steps force the new seed's top
   three bits to be 110. Its highest bit has index k by edge growth.
4. From tick d onward the new seed follows the original orbit. Its
   six-back bit at k−6 is therefore the original bit at 2k−p−6.
   When this is one, deleting the leading bit causes immediate failure.

Increasing k by two moves this test four ticks ahead. Two resets cannot
be four ticks apart. Hence one of k and k+2 has a mandatory permanent
repair. This proves `forced_pair` and `dense_forced`.

[Residues.lean](Residues.lean) gives another restriction. Increasing k
by ten moves the test twenty ticks ahead. If the tests eventually all
read zero on this progression, every intervening pair of gaps must be
10+10. This would make the observed column eventually periodic, excluded
by the official `col_not_eventually_periodic` for nonzero finite rows.

[Deadlines.lean](Deadlines.lean) proves two independent criteria. Each is
equivalent to mass divergence. Write cleared(k,H) when all eligible
mandatory adjacent repairs at width k fail by H.

* `finite_windows_iff` asks for arbitrarily late windows of four consecutive
  widths cleared by a common finite H. The deadline may vary by window.
* `finite_residues_iff` permits choosing any two consecutive residue classes
  modulo 10. Each sufficiently large width in them must have a finite
  clearing deadline, which may depend on the width.

Neither unbounded condition has been proved.

### History certificates

Formalize supplied [HeadBand.lean](HeadBand.lean), which proves a
400-cell moving band theorem. [History.lean](History.lean) uses the
official [Rule30LateTwins](https://github.com/WolframInstitute/Rule30PrizeKit/blob/d21a0ec7e678d5018ce13e6acfb89831801dac7b/lean/Ruliology/CellularAutomata/Rule30LateTwins.lean)
backward synchronization lemma to recover 34 ticks at age 1474.
[Band500.lean](Band500.lean) extends the band to 500 cells and supplies
the routes for 44 ticks. Each listed inverse step uses a 010 or 011110
factor entirely inside the band of agreement. Lean checks every route
and both possible new bits in every band extension. The generating script
is outside the trusted proof.

```sh
python3 mass/gen_history.py | cmp - mass/Band500.lean
```

## A fixed 38-bit suffix

[Triple.lean](Triple.lean) adapts the paired-history idea from Formalize
to preserve the 8156 suffix on **every** member of a triple.

Take a late reset at time t. Use d = 38 or 42 preceding ticks and write
W = p+t. Both lengths begin with gaps 10 and 6. The remaining gaps are
the three permutations of (6,6,10) for 38 and of (6,10,10) for 42. All three
repairs of width parameter k = W−d then reach the same row at time d.
Their six-back tests read that common row at W−2d−6. The two tested
times differ by eight, which cannot separate two resets. At least one
of the triples therefore consists entirely of mandatory repairs.

The first path in each triple starts with the same 38 observations. This
fixes 38 low bits to **0x301c9f8156**. By `low38_iff_mass`, it suffices to
clear this suffix at arbitrarily late intervals of 14 consecutive widths.
Each width uses D=k, the first observation affected by the top bit. The
14-width condition and the four-width condition use different suffixes.

### Suffix audit

```sh
c++ -std=c++17 -O3 -Wall -Wextra mass/switch_scan.cpp -o /tmp/rule30-switch
/tmp/rule30-switch 220 > /tmp/rule30-switch.csv
cmp /tmp/rule30-switch.csv mass/switch220.csv
python3 mass/verify_switch.py /tmp/rule30-switch.csv
```

The traversal visits B35 words, reconstructs each new initial bit by
diagonal XOR, and prunes on the fixed 38 bits. At k it requires leading
110 and a forced tick. It follows each accepted seed with zero higher
initial bits until rejection. The suffix fixes the parent because k ≥ 38.
A blank deadline means there were no candidates at that width.
The program exits with an error if any candidate reaches horizon 320.

For k from 38 through 220 the scan counted **18,870,525** candidates.
All failed by horizon 248. The independent Python forward simulation
checks every displayed witness and recomputes every count and maximum
through k=123. [Delay220.lean](Delay220.lean) verifies survival through
247 and rejection at 248 for the reported k=220 witness. The large
enumeration is experimental and does not imply the unbounded claim.

## Kernel-checked rejection bounds

[Cut124.lean](Cut124.lean) exhausts every accepted length-124 trace
beginning with the first 11 observations of residue 8156. It splits the
tree into independent subtrees and checks packed reconstruction followed
by actual zero-wall evolution. This is the slowest part of check.sh
(about nine minutes for this file on the development machine).

[CutProof.lean](CutProof.lean) proves the reconstruction formula and
connects this check to arbitrary integer seeds. Every seed below 2^124
ending in 8156 is rejected by horizon 141. An explicit seed survives
140. For parents of width k=123 beginning with 10, the repaired seed
has top three bits 110. The stronger bound is 138 in this case.
`sharp123` proves cleared(123,138) and the failure of cleared(123,137).
`first_124` proves cleared(k,141) for every k ≤ 123. These results
upgrade the earlier finite deadline experiment to proofs. They leave
arbitrarily late windows open.

## Counting widths that reach one common row

The next results use Formalize's idea of counting distinct widths at a
meeting. Here the count is taken separately for each endpoint. It is
enough to exclude large counts even if different endpoints together
account for every width. All the unbounded criteria below remain open.

### Why one third appears

Suppose y survives forever. Put p = floor(log₂ y). For k ≥ p+1921 with
k and p of the same parity, sample the original trace at time 2k−p−6.
A one forces a mandatory 8156 repair at k. The construction in
[ForcedSwitch.lean](ForcedSwitch.lean) now retains the equality of its
later rows to the original orbit at every common top index m ≥ k+42.

A zero forces the next two samples to be ones. They occur four and eight
ticks later, both impossible reset gaps. Thus a zero can be charged to a
group of six consecutive widths containing two hits. A one at the start
of a group pays for two widths with one hit. This second outcome must
recur. Otherwise the original trace would reset every twelve ticks.
Each twelve consists of two gaps of six. The official
[zero-wall Jen clock](https://github.com/WolframInstitute/Rule30PrizeKit/blob/d21a0ec7e678d5018ce13e6acfb89831801dac7b/lean/Ruliology/CellularAutomata/Rule30ZeroBoundary.lean)
bounds how long this periodic stretch can last. From k, the first
increase in the score (three times the hit count minus the width span)
is reached by width 2k+17. [Pressure.lean](Pressure.lean) iterates this
bound and controls the final incomplete group.

### Finite test

Fix n and H. For every k < n and mandatory parent x of width k, take
the repaired seed x+2^k. Require survival for n+42−k+H observations.
Group the repairs by their entire row u after n+42−k steps. Let L(u)
count the **distinct widths** in that group. A width counts once even
when several of its seeds reach the same row. There are finitely many
possible endpoints since u < 2^(n+43).

[Meetings.lean](Meetings.lean) proves that if y survives forever, the
specific row u obtained by advancing y for n+42−p steps satisfies

    n + r ≤ 3 L(u) + p + 1926    whenever    2^r (p + 1939) ≤ n + 17.

This holds for every H. Consequently, to establish mass divergence it
suffices to find a fixed C and arbitrarily large n with some finite H
such that every endpoint satisfies 3 L(u) ≤ n+C. The reverse direction
also holds. The allowance C may be positive. The theorem does not assume
a uniform death time across different n.

[MeetingCap.lean](MeetingCap.lean) proves an upper bound. With H ≥ 10,
each nonempty group has just one width parity, since its common future
contains a zero that must occur at even time for every repair. Applying
the checked cutoff through width 123 leaves at most one parity among
the remaining widths. In particular, **3 L(u) ≤ n for every u and every
n ≤ 370 at H = 141**. The index 370 is a bound on n in this grouped test.
It does not certify rejection of individual seeds of width 370.

### A second test using predicted origins

For H ≥ n and sufficiently large n, a permanent y would give a nonempty
endpoint whose arriving widths in the range n+48 ≤ 2k and k < n are
exactly those satisfying both conditions below.

* k has the parity of p.
* The trace from u reads one at time 2k−n−48.

The second condition reads the six-back bit on the common future. In
[Predictions.lean](Predictions.lean), `missing_iff_windows` proves that
the requested arbitrarily late four-width gaps are equivalent to finding
arbitrarily large n with some H ≥ n where every nonempty endpoint, for
each proposed parity, lacks at least one predicted origin.

### Uniform even bound and a single endpoint test

[EvenCap.lean](EvenCap.lean) proves **20 L(u) + 1151 ≤ 9 n** for every
n ≥ 200, H ≥ n and group containing an even width. In the common future,
five consecutive even widths sample every fourth tick. A reset must
occur at one of these samples because both possible gaps are 2 modulo
4 and at most 10. This rules out one of the five widths. Combining the
result with the parity bound on the earlier widths gives **3 L(u) ≤ n**
through n = 496 in this range. At larger sizes any even violation needs
an origin k with 30 k < 7 n + 267. The asymptotic upper bound of 9/20
still exceeds 1/3.

[FiniteTransfer.lean](FiniteTransfer.lean) and [OriginLeader.lean](OriginLeader.lean)
let us test one row. Choose the smallest arriving width j across all
groups and break ties by the smallest endpoint u. Empty tables pass.
For H ≥ n, an odd j forces every odd width from j + 1887 up to n − 1
to arrive at u. In particular n ≤ 2 L(u) + j + 1888.

[LeaderLoad.lean](LeaderLoad.lean) proves that the following condition
is equivalent to both SparseMeetings and MassDiverges. For every N,
find n, H and d with 2^d (N + 1) ≤ n ≤ H such that the chosen row passes
the applicable test.

| Earliest width | Required bound |
|---|---|
| Even | 3 L(u) ≤ n + d |
| Odd | 2 L(u) + N ≤ n |

If a permanent seed exists, a fixed permanent repair bounds j from
above for all sufficiently large n. Among the finitely many possible
sources of these bounded widths, all mortal ones eventually disappear.
The chosen row then has a permanent source. For even j, applying
joint_pressure with r = d + k + 1927, where k bounds j, contradicts
the even test for sufficiently large N. For odd j the preceding lower
bound contradicts the odd test. The reverse implication follows from
eventual rejection at each fixed mass budget.

[OneOrigin.lean](OneOrigin.lean) tests a single predicted arrival.
[EarlyProbe.lean](EarlyProbe.lean) allows the sample to precede the
common row by using an original source. Align b to the parity of j,
then advance two more widths if the six-back reading is zero.
A missing selected arrival for b = ⌈n/3⌉ + 1887, n ≥ 2840 and H ≥ n
gives 3 L(v) ≤ n for every endpoint v at that size. Proving that such
misses occur for unbounded b, even allowing arbitrary n > b + 3 and
H ≥ n, remains open.

### Counting only arrivals that agree with one source

[FinitePressure.lean](FinitePressure.lean) and [SplitScale.lean](SplitScale.lean)
integrate Formalize's finite pressure and separate parity arguments.
The original test passes at n = H = 495 with d = 0 for every N ≤ 125.
For odd n ≥ 200, H ≥ n and odd origin j, the full count always satisfies
2 L + 125 ≤ n. The unbounded odd test still needs arbitrarily large N.

[SampleCap.lean](SampleCap.lean) uses one finite source y of the first
endpoint u at width j. Let C count those arriving widths k ≥ j of the
same parity as j where y reads one at 2k−j−6. We have C ≤ L. An arrival
joining the orbit after that observation can contribute to L without
contributing to C. For H ≥ n the following bounds hold.

| Hypotheses | Bound |
|---|---|
| 2^r (j + 1939) ≤ n + 17 | n + r ≤ 3 C + j + 1926 |
| j even, j ≥ 6, 2^r (j + 35) ≤ n + 27 | 5 C + 2 j + r ≤ 2 n + 4 + 2 (n mod 2) |

For the upper bound, after a sampled reset at width k there is another
within ten widths. A gap shorter than ten saves at least one unit in
the score 5 C − 2 n. A run of full gaps forces pairs of ten-tick blocks.
The official Jen clock forces a saving by width 2k + 27, provided the
search extends that far. Iterating gives the r term.
[SampleTest.lean](SampleTest.lean) proves the uniform version for even
leaders. For any R, if n ≥ 200 and n ≥ 2^(R+6) (R+41), then 5 C + R ≤ 2 n,
even if the chosen leader and source vary with n.

The theorem `SampleCap.mass_iff` permits replacing the even test by
3 C ≤ n + d for **one** source of the first endpoint. The odd test
still uses L. A pass at the explicit scale in `shrink` clears an entire
smaller table. The even inequality with d = 0 holds for 200 ≤ n ≤ 732,
so the combined test passes for odd n from 201 through 731 at N = 125.
These are table bounds, not individual seed rejection deadlines.

The gap between two fifths and one third remains. One possible route
is to certify arbitrarily large cleared odd widths and arbitrarily large
cleared even pairs k, k+2 or k, k+4. The two searches are independent.
For the even test, `SampleCap.pair` allows k ≥ 1886 + ⌈(n+18)/6⌉
with H large enough for both deadlines. No unbounded family of these
certificates has been established.

### Leading 100 bits and trailing 80 bits

[Odd34.lean](Odd34.lean), [Odd80.lean](Odd80.lean) and
[OddDescent.lean](OddDescent.lean) integrate Formalize's suffix and
finite descent proofs. Every permanent source with odd highest bit j
would produce twelve repairs at every odd width k ≥ j+4714. The
80-bit suffixes are distinct. The repairs meet after 90 to 98 ticks.

[Outer100.lean](Outer100.lean) extends the verified band to 1,200 bits
and prescribes 100 ticks of history while preserving the outer 100 bits.
Regenerate the extension with `python3 gen_band1200.py | cmp - Band1200.lean`.
[Frame80.lean](Frame80.lean) proves that for either parity, at every
marked width k ≥ j+5173 of matching parity, all twelve repairs can also
have the exact leading 100 bits of the original orbit at width k.
Marked means that the source reads one at time 2k−j−6.

[FramePhase.lean](FramePhase.lean) proves the leading pattern is one
of eight possibilities and repeats after eight widths. For each base
width b and each possible pattern h, search at widths k = b + 8r.
Each pattern may use a different r, suffix and deadline. A block at
(k,h) rules out one prescribed suffix for that pattern by a finite
deadline. The exact phase criterion asks for the following.

* Odd b requires a block at (k,h).
* Even b also requires a block two or four widths later with the
  corresponding advanced pattern. Two resets cannot be four or eight
  ticks apart.

[PhaseCounts.lean](PhaseCounts.lean) identifies the odd condition with
unbounded odd-origin deficits and the even condition with the sampled
one-third test at arbitrarily large sizes. The two searches may use
different sizes and observation horizons.

### Checked range for the restricted tests

[FrameCut.lean](FrameCut.lean) fixes the suffix 593562502978903736287574
modulo 2^80. For a seed of highest index k, its outer 100 bits must be
in the verified eight-element set. Every such seed with k ≤ 210 fails
by observation 230. The checker reconstructs the unknown lower bits
from legal traces and appends each possible high part. The cutoff
applies only with both restrictions.

[FrameTests.lean](FrameTests.lean) defines Fits(k,H) by these restrictions
and survival through H. The theorem `tests_iff` proves that both tests
below together, at unbounded scales, are equivalent to MassDiverges.

| Test | Finite result | Remaining target |
|---|---|---|
| O counts odd k below n satisfying Fits(k,H), across all endpoints | 2 O + 210 + (n mod 2) ≤ n for n ≥ 211 and H ≥ 230 | For every N find n > N and H ≥ n with 2 O + N ≤ n |
| Use C only for even entries j satisfying Fits(j,H) | 3 C ≤ n for n ≤ 1260 and H ≥ max(n,230) | Obtain this bound at arbitrarily large n with H ≥ n |

In the even test, Fits is a condition on the index. The witness can
differ from the source used to compute C. In the odd test, O counts
widths admitting a seed, even if it is not a mandatory repair.
These restrictions preserve any hypothetical permanent obstruction
at sufficiently late widths. The checked cutoff 210 is below the
threshold for applying the new history construction to force descent.
The asymptotic gap and the unbounded odd deficit remain open.

### Two representative heads and a finite induction

The eight heads form two cycles under two time steps. [PhaseTransfer.lean](PhaseTransfer.lean)
checks that advancing 0, 2, 4 or 6 steps always reaches one of
`Frame80.reps`, entries 0 and 5 of the zero-indexed list `s100`.
[PhaseCover.lean](PhaseCover.lean) now uses **one test per offset and
representative** for each parity. For a base b and each choice of d
in {0,2,4,6} and h in reps, choose k = b+d+8r and one of the twelve
suffixes. Rule out by D every seed with highest bit k, head h and that
suffix. This includes seeds whose top cell can be deleted without
immediate failure. The stronger test removes the paired-width requirement
in the even case. Each test may use a different r, suffix and D.
A cover uses any T at least k+max(99,D) for all eight choices.

[PhaseBatch.lean](PhaseBatch.lean) verifies both heads at each k from
225 through 232, with the fixed code and D = 142. This gives covers at
b = 225 and 226 with T = 374. The width index counts from zero.
The computation reconstructs the unknown low part from accepted trace
continuations and checks the two possible high parts in Lean's kernel.

[PhaseStep.lean](PhaseStep.lean) and [PhaseLinks.lean](PhaseLinks.lean)
integrate Formalize's exact predecessor test. For a larger row y at
index k, search 13 candidates for a row x at k−8 with the same head
and code. A link requires x to pass 115 observations and its row at
time 106 to equal y's row at time 98. After the next common reset,
survival of y transfers to x with eight additional observations.

[BandRewind.lean](BandRewind.lean) permits a prescribed 100-tick history
from a terminal row whose outer 1,200 bits lie in the checked set.
It needs no given history of the remaining cells. [PhaseRetreat.lean](PhaseRetreat.lean)
and [PhaseResidual.lean](PhaseResidual.lean) show that for k ≥ 1217,
the deeper band at tick 82 and survival through 107 force a link.
The predecessor retains the leading 100 bits. The proof does not
guarantee that its own deeper band has settled at tick 82.

[PhaseInduction.lean](PhaseInduction.lean) proves that mass divergence
is equivalent to termination of the following remaining cases.

* The highest bit k is at least 233, the head is in reps and the
  suffix is the fixed code.
* All 13 candidates fail the link test.
* For k ≥ 1217 the deeper band is outside the certified set at tick 82.

For a finite cover at b ≥ 225, `screen_cover` only needs these cases
through b+6 of the matching parity to fail by T−k, with T ≥ 374 and
T ≥ b+113. This keeps the sum of width and deadline fixed in the
induction. The theorem `base_counter` checks failures of the simpler
deadline shift for both parities. The base exclusions at k = 231 and
232 hold at 142, yet rows at 239 and 240 with the corresponding heads
survive 150 and fail at 151. Both miss all predecessor links.

### Returning to the original endpoint counts

[PhaseDeep.lean](PhaseDeep.lean) excludes sources of matching parity
whose outer 1,200 bits have settled by top index b+90.
[PhaseBounds.lean](PhaseBounds.lean) uses the certified settling time
5163. A cover at b excludes every source with matching top index
j ≤ b−5073 when b ≥ 5073 and the available observation count is at
least T−j. For the full endpoint table with n+42+H ≥ T, n ≥ 52 and
H ≥ n, the following implications hold.

| Cover | Additional condition | Full count at a matching endpoint |
|---|---|---|
| Even b | 30(b−5072) ≥ 7n+267 | 3 L ≤ n |
| Odd b | b ≥ N+5073 and N < n | 2 L + N ≤ n |

There is also a common test for both parities. Let A be the count of
indices k below m of the chosen parity satisfying Fits(k,D).
The theorem `savings_mass` shows it suffices to make m−2A arbitrarily
large separately for each parity. For a nonzero source of top index j
surviving m+max(99,D)−j observations, the bound m ≤ 2A+j+5074 holds
for its parity. The theorems `even_from_deficit` and `odd_from_deficit`
give explicit conversions back to the full counts.

[PhaseWitness.lean](PhaseWitness.lean) gives the finite contrapositive.
Under the corresponding scale and parity conditions above, with
b ≥ 225 and n+42+H ≥ max(374,b+113), a row exceeding its bound
forces a remaining case at some k between 233 and b+6 of the same
parity, surviving n+42+H−k observations. The theorem `failure_iff`
also locates a permanent remaining case if mass divergence fails.

The finite covers above are too early to use the general settling
bound. Neither unbounded savings nor termination of all remaining
cases has been proved.

### Two heads and the first ten-tick gap

Here k is the zero-based top bit index, so the row has k+1 bits.
The selected 100-bit head starts at q = k−99. All rows below have the
fixed low 80 bits `Frame80.code`. Horizons count observations starting at
time zero.

* [PackedRange.lean](PackedRange.lean) rules out survival through 174
  observations for both heads at every k from 233 through 256, with no
  restriction on reset history. [PackedSharp.lean](PackedSharp.lean)
  gives a row at k = 248 surviving 173 observations.
  [ParallelTrace.lean](ParallelTrace.lean) stores candidate traces in
  disjoint bit intervals and reconstructs their columns together.
  [PackedCover.lean](PackedCover.lean) proves that a mismatch in the
  visible part of the head excludes the candidate.
* [HeadUniform.lean](HeadUniform.lean) proves that for every q ≥ 158,
  a row following the six-tick clock from time 74 up to but excluding q
  fails by horizon q+19. The head follows the free bits immediately.
  [HeadSharp.lean](HeadSharp.lean) proves that a row with the second head
  at q = 20,947 survives q+18 and fails at q+19. This sharpness concerns
  the clock family, without any unmatched condition.
* [HeadSwitch.lean](HeadSwitch.lean) shows that survival to q+19 forces
  a first ten-tick gap starting at a reset j ≥ 74, with j+6 < q.
  The initial six-tick clock holds through j. The ten-tick gap can end
  beyond the boundary.

The Formalize session supplied the 84-bit repetition and clock lemmas
in [Repeat84.lean](Repeat84.lean) and [RepeatClock.lean](RepeatClock.lean).
[HeadBoundary.lean](HeadBoundary.lean) identifies the row uniquely from
the clock and head. For q = 1102 + 84m + r, [HeadOrbit.lean](HeadOrbit.lean)
removes complete repeated blocks while tracking a finite low part of
the remaining tail. [HeadCases.lean](HeadCases.lean) gives 168 closed
lists, one per head and residue, with 1,017 entries in total. Each list
contains the initial state, is closed under the next block, and certifies
failure within its deadline. [HeadDispatch.lean](HeadDispatch.lean)
covers all residues and all m. [HeadSmall.lean](HeadSmall.lean) checks
the 944 earlier boundaries from 158 through 1101 using the same forced
prefix.

[CombinedFrontier.lean](CombinedFrontier.lean) joins these results with
Formalize's [MixedClock.lean](MixedClock.lean) and [GapPairs.lean](GapPairs.lean).
[MixedTriple.lean](MixedTriple.lean) uses Formalize's
[EarlyMixed.lean](EarlyMixed.lean) to show that for any s ≥ 0, survival
to k+2s−52 forces a triple of consecutive gaps starting in [s, k+2s−63)
with exactly one equal neighboring pair. The four possibilities are
(6,6,10), (6,10,10), (10,10,6) and (10,6,6). The proof starts at a reset
within nine ticks of s and follows the comparisons up to their first change.

The theorem `Frame80.combined_failure` says that mass divergence fails
exactly when a permanent residual row exists at k ≥ 257 with the first
ten-tick gap above, the triple condition for every s, and both of the
following properties for every s ≥ 5163.

* Two consecutive unequal reset gaps start at some j in [s, k+2s−1022).
* Two consecutive equal reset gaps start at some j in [s, k+2s−851).

The remaining question is whether a mixed history meeting these
conditions can survive forever. These conditions alone do not prove
mass divergence.

### Both directions of change

[MixedClock.both_directions](DirectedTriple.lean) takes a selected row at k ≥ 257, any starting tick s and survival through 7k + 8s − 430 observations. In the half-open interval [s, 7k + 8s − 441), one triple must start with 6 and end with 10, and another must start with 10 and end with 6. The middle gap in either triple can be 6 or 10.

The proof counts how often a chosen gap length appears in a sliding pair of consecutive gaps. The count lies between zero and two. If one direction of change is missing, the count can only increase or stay fixed. Each of three successive applications of the triple theorem forces a strict increase somewhere, which is impossible. Applying this argument in both directions gives the recurrence bound.

The theorem `Frame80.directed_failure` adds these conditions for every s to the counterexample characterization. It leaves open whether all four individual triples must recur and whether any such infinite survivor exists.

### Branching and mixed schedules

[MixedFrontier.lean](MixedFrontier.lean) combines the two lines of work.
With the same 80-bit suffix and either selected 100-bit head, the
original mixed frontier starts at **265**. [Frontier273](Frontier273.lean) raises this to **273**. Formalize's
[Screen264.lean](Screen264.lean) and [Frontier265.lean](Frontier265.lean)
exclude every history at indices 233 through 264 by 181 observations.
A witness at 264 survives 180. Formalize also contributed the synchronized
transfer in [PhaseTransfer.lean](PhaseTransfer.lean), [DirectedTriple.lean](DirectedTriple.lean)
and [FourTriples.lean](FourTriples.lean). The latter separates two cases
where a double gap eventually disappears from the case where all four
mixed triples recur. The recurrence of all four is still conditional.

#### Which mixed schedules fail?

Let k be the top index of a nonzero seed and t the starting time.
The official Jen clock implies that the traces starting at a < b must
differ at some offset at most k+b. [ResetFork.lean](ResetFork.lean)
turns this into a bound on the first different reset gap.

* [ResetMachine.lean](ResetMachine.lean) considers a deterministic machine
  with M states, one output gap per state and one transition per reset.
  If t is a reset and the machine gets every gap right at resets through
  B = k + 2(t + 10M), the seed cannot survive B+11 observations.
* [MixedSchedule.lean](MixedSchedule.lean) starts with any two nonempty
  words A and B. Set W₀ = A, W₁ = B. Each subsequent word consists of
  any positive number of copies of the newer word followed by the older
  word. Counts may vary without bound. When A and B are made of legal
  reset blocks, every stage is also made of legal blocks. One copy at
  each stage gives Fibonacci concatenation.
* The words from W₁ onward are nested prefixes. With
  K = max(k+t, length A, length B), the observed column must disagree
  with their limit at some offset strictly below **62K**. The theorem
  concerns matching the schedule. The seed could still survive by taking
  another legal gap.

[GapPowers.lean](GapPowers.lean) bounds a repeated word followed by
a prefix of itself. [ResetPowers.lean](ResetPowers.lean) bounds the
number of ticks spent copying one word before the next concatenation.
[GapExpansion.lean](GapExpansion.lean) considers the first stage longer
than K. If the trace still agrees, that stage and its successor have
lengths at most 4K and 10K. Further repetitions would already violate
the overlap bound, while successive single copies force a longer
overlap within the same deadline. The constant 62 is an upper bound.

#### Repeated histories with different continuations

[GapMemory.lean](GapMemory.lean) proves a finite branching requirement.
Fix a start s, a history length n in gaps, and a phase period p > 0.
Write B = k + 2(s + 9 + 10p·2ⁿ). Survival through B+11 forces two
reset times a < b at or after s, congruent modulo p, with b−a ≤ 10p·2ⁿ.
They have the same next n gaps and different following gaps. The later
decision starts by B. This forces some history to have both continuations
at every length, without saying every history does.

[GapSpatial.lean](GapSpatial.lean), [ForkRewind.lean](ForkRewind.lean)
and [ForkCriterion.lean](ForkCriterion.lean) convert these two histories
into rows with the exact selected head. [ForkChain.lean](ForkChain.lean)
moves both top indices forward by eight while moving the first differing
bit back by eight. The rows can change at each step.

[Frame80.block_iff](ForkScreen.lean) gives an equivalent finite test at
unbounded scales. For each head and arbitrarily large s, choose a chain
length N+1 and a common observation horizon H. Set d = floor((8N+8)/6).
Consider all i, j and q satisfying

* s ≤ i < j, i ≡ j modulo 8, j−i ≤ 80·2ᵈ,
* j+8N ≤ 4s + 160·2ᵈ + 102 + 10d,
* q ∈ {100, 102, 104, 106}.

For each such choice it suffices to find **one** step u from 0 to N
and **one** of the twelve prescribed suffixes for which no pair of
H-survivors at top indices i+8u and j+8u with that head and suffix
first differs at bit q+8(N−u), counting from bit zero. The same i, j
and q would have to work for every step and every suffix if a permanent
counterexample existed for that head. Establishing this test at
arbitrarily large scales is open. Mass divergence remains unproved.

[Tighter chain tests](RECURRENCE.md#tighter-chain-tests) reduce these ranges for general histories and for either missing double.

### How much of a row needs testing?

[FreePrefix.lean](FreePrefix.lean) constructs independent pairs with first differences at 100+8n. The same construction works when avoiding either chosen double after tick 98. [The resulting lower bounds](RECURRENCE.md#how-long-the-tests-must-run) apply to tests allowing different pairs at each step. The common-orbit test below imposes an additional condition.

### When synchronized chains must break

Indices are zero-based positions of the highest live bit. A chain has
N+1 pairs at indices i+8u and j+8u for 0 ≤ u ≤ N. Their first difference
is at bit q+8(N−u), where q is 100, 102, 104 or 106. In
`FiniteRun.Common` all twelve suffixes at every step share the same
forward orbit from the tick-98 comparisons. The top 1200 bits at those
comparisons must lie in the settled set.

* `ChainCut` excludes separation 8 at every scale for these comparisons.
  `FiniteRun.bounds` proves j ≥ i+16 and j ≥ q+8N+989 when i ≥ 1101,
  i < j, the indices agree modulo 8 and H ≥ q+8N+24. The second bound
  comes from comparing the overlapping settled bands in `ChainSlope`.
* For separation 16 and q = 100, `FiniteRun.Possible` asks for the
  specific orbit and survival to 124+8(N−u) at each step. For i ≥ 1209,
  i ≥ 8N+1073 is necessary and i ≥ 8N+1156 suffices for either head.
  The thresholds differ by 83. Thus arbitrarily long finite chains exist.
* `FiniteRun.mass_iff` in `OrbitScreen` reduces divergence to excluding
  Common throughout finite windows at arbitrarily large scales s for
  each head. Write R = `MixedClock.radius 0 N`. The test uses i ≥ s,
  j−i ≤ R, j+8N ≤ 4s+2R and H ≥ 130+8N. For s ≥ 1209,
  `FiniteRun.required` proves that success requires
  **4s+2R < H+16N+1048**. Otherwise `common16` constructs a witness
  at the upper edge. Whether sufficiently long tests succeed remains open.

### Four prescribed rows

`ChainPrefix.block_square_iff` gives a second equivalent test. For each
head and residue modulo 8, find arbitrarily large starting indices in
that residue where some horizon excludes `Square`. This fixes four
trace prefixes at i, i+8, i+16 and i+24. The two pairs split at 108 and
100 and the four trajectories merge by absolute top index i+122.

`break317` excludes this configuration for 233 ≤ i ≤ 317 at horizon
232. The first row alone suffices. At i = 317 a row with the prescribed
135 observations survives 231 and fails at 232 (`ChainRange.lean`).
This witness concerns the first row only. Unrestricted mixed histories
remain open from index 273. Regenerate the 1800-bit band certificate with
`python3 gen_chain_band.py | cmp - ChainBand.lean`.

### Short chains and missing histories

All results in this section are in the Lean namespace `ResetCount`.
A reset endpoint Y has low bit zero. A legal history of length d between
resets consists of complete blocks of length 6 or 10. Their number C(d)
satisfies C(0) = 1 and C(d) = C(d−6) + C(d−10) for positive d, with
negative arguments contributing zero.

The theorem `ResetCount.exact_iff` in
[ResetFiber.lean](ResetFiber.lean) proves that C(d) distinct rows
surviving d+11 observations and reaching the same reset endpoint after d
ticks exhaust all legal histories. Each history has at most one such row
by joint injectivity of the trace and endpoint. The bound also holds for
any subset of rows, including those with a prescribed head and index.

* [ShortPropagation.lean](ShortPropagation.lean) proves that a
  `FiniteRun.Common` chain at starting index k ≥ 1209 and horizon T forces
  at least 750 distinct survivors at **every** index k+8u+8 with
  8u+117 ≤ T. They survive T−8u−8 observations and share a settled row
  at tick 98. Those shared rows lie on one orbit. This holds even for
  N = 0 and u beyond the last chain step.
* [FullScreen.lean](FullScreen.lean) proves a stronger result for
  i ≥ k+7912 with i ≡ k modulo 8. For either representative head,
  survival through i−k+158+H forces a common reset endpoint Y and
  an even D from 150 through 158. At indices i+8u for u = 0,1,2,3
  there are C(D−8u) distinct rows reaching Y in D−8u ticks and surviving
  H more observations. At i this gives at least 154,603 rows, including
  at least 230 per prescribed 80-bit suffix. The per-suffix bound is
  C(D−74) because the first six observations after tick 74 are shared
  by both block types.
* [MissingHistory.lean](MissingHistory.lean) gives an equivalent test
  for mass divergence. For each representative head and residue modulo 8,
  find arbitrarily large i of that residue and some H ≥ 11 such that
  for every even D in [150,158] and every reset endpoint Y, at least
  one legal length-D history is missing among rows of that head and
  index reaching Y and surviving D+H observations. The missing word can
  depend on D and Y. The theorem `break_chain` excludes every aligned
  chain starting at 99 ≤ k ≤ i−7912 at horizon i−k+158+H.
* [FullBarrier.lean](FullBarrier.lean) constructs simultaneous families
  for both choices of head whenever i ≥ 1799 and 11 ≤ H ≤ i−1641.
  It takes D = 158 and realizes all 313,701 histories at i. Consequently
  the missing-history test must go strictly beyond that range.

The existence of missing histories at arbitrarily large indices remains open.

### What one permanent seed would imply

[EndpointTotal.lean](EndpointTotal.lean) proves `Endpoint.abundance`.
If any finite seed survives forever, there is an infinite arithmetic
progression of top indices with step 16. At each such index at least
**185,431,544,730 distinct finite seeds** of that same width and head
survive forever and merge into one later row of the original orbit.
The common merging time D lies between 308 and 316 ticks. The count
is exactly C(D) for the chosen endpoint, by `Endpoint.maximal`.

The proof first preserves 1,800 leading bits while prescribing up to
158 observations, using the 3,800-bit certificate in [EndpointBand.lean](EndpointBand.lean).
It then prescribes 158 earlier observations while retaining the leading
100 bits. A legal gap may cross the join. Requiring a reset there would
only give the product bound 154,603 × 313,701.

[EndpointTest.lean](EndpointTest.lean) reduces the missing-history test
to exactly 158 steps and two specific leading 1,800-bit patterns.
For each pattern and each residue modulo 16, one must find arbitrarily
large free lengths q and some H ≥ 11 excluding every endpoint with that
pattern above q low bits. In this class any surviving endpoint realizes
all the legal histories for a compatible head. The required exclusions
remain open. Regenerate the certificate using
`python3 gen_endpoint_band.py | cmp - EndpointBand.lean`.

### Two successive histories

[PairCount.lean](PairCount.lean) strengthens the count to **1,554,605,830,999** with D between 332 and 340. The [new certificate](PairRoutes.lean) rewinds 174, 176, 178, 180 or 182 steps at each of the two selected phases, keeping 1,935 leading bits. Another 158 steps of reconstruction preserve the selected 100-bit head. Gaps may cross that join. Regenerate the routes with `python3 gen_pair_routes.py | cmp - PairRoutes.lean`.

[Endpoint.double](PairTest.lean) gives a second consequence. Choose any legal 158-tick history v for the endpoint Y. The remaining 16–24 ticks can be filled by complete legal blocks. If the original orbit survives forever, a permanent Y with that history must exist at the aligned width. Every legal 158-tick history w leading into that Y is then possible.

Write q for the number of bits below the original 1,800-bit pattern. The extra 135 fixed bits leave q − 135 free. [Endpoint.pair_iff](PairTest.lean) proves mass divergence is equivalent to the following test. For each of the two patterns and each residue class modulo 16, find arbitrarily large q in that class, some H ≥ 11 and a legal pair (w, v) such that no candidate surviving 158 + H observations has w before Y and v starting at Y with the required leading bits.

[Endpoint.pair_floor](PairFloor.lean) proves H > q − 135 is necessary at every q ≥ 293. Before that boundary every pair can be realized by a finite seed. [Endpoint.window](PairCut.lean) proves that the second history consisting of 23 six-tick gaps followed by two ten-tick gaps rules out every first history at H = 209 for 294 ≤ q ≤ 333. The earlier deadline was 240. The example in `sharp_probe` survives 208 observations, so 209 is sharp for this endpoint test. This covers each residue at least twice. The existence of successful tests at arbitrarily large q remains open.

### Which continuations can be excluded?

A **continuation** here is the sequence of observed bits after the second 158-tick word. The endpoint Y at the start of that word has one of two prescribed 1,935-bit leading patterns. The parameter q counts the bits below the original 1,800-bit pattern, so q − 135 bits remain free.

**Why the first word cannot settle the question.** [Endpoint.first_free](SparseTails.lean) shows that for any legal pair (w, v), q ≥ 293 and H ≥ 11, the pair is missing exactly when no eligible Y beginning with trace v survives H observations. If such a Y exists, every legal w leading to it is possible. A permanent seed would also force choices for all v that reach the same row after 182 ticks, as proved in [Endpoint.forced](JointPair.lean).

**A finite list of predictions.** Choose any N predicted continuations before choosing the width. They may be aperiodic. For any A ≥ 293, [Endpoint.clear_block](BlockEscape.lean) finds 16 consecutive q values in the interval from A to A + 16(N + 1) − 1 where no eligible Y matches any prediction for the first A + 16(N + 1) + 40 continuation bits. This holds for both leading patterns and covers all residues modulo 16 together.

The proof uses an 18-bit comparison of the leading patterns after 158 steps. At two different widths, equal observation prefixes would force equal low bits of the two evolved rows. The checked leading patterns disagree within the first 18 bits of their overlap, or against the zeros beyond the shorter row. Each prediction can therefore match at most one width. [GrowingCover.lean](GrowingCover.lean) also treats predictions with individual starting ticks.

**What that leaves open.** [Endpoint.short_survivors](BlockCriterion.lean) proves that every pair still occurs through H = q − 135 in the same block, despite avoiding the list. To prove mass divergence via `block_iff`, it would suffice to cover all surviving continuations for one chosen v per width and leading pattern with the same N predictions across 16(N + 1) consecutive widths, at arbitrarily large scales. No such covering theorem has been proved.

**A mixed pattern with an arbitrary earlier history.** Put D = 84 × 2¹²⁵. For A = Dm, [WaveProbeTransfer.lean](WaveProbeTransfer.lean) excludes a run of six-tick gaps lasting A ticks followed by 23 six-tick gaps and two ten-tick gaps when the number of free bits lies between A + 159 and A + 198. The deadline A + 209 is sharp for that family.

[Endpoint.moving](MovingProbe.lean) allows this pattern to begin later. At every q ≥ 293 a start tick t between 158 and D + 467 and a pattern length can be selected so that survival through q + 2D + 849 excludes the pattern at t. For q ≥ 4D + 2,000, a start between q/2 and q works by observation 3q. The start and length depend on q. The proof leaves earlier observations unrestricted. `combined_block` excludes both the selected pattern and the finite list on a common block of 16 widths. **Other mixed continuations remain possible.**

### Full 16-bit suffix experiment

```sh
c++ -std=c++17 -O3 -Wall -Wextra mass/switch_scan.cpp -o /tmp/rule30-switch
/tmp/rule30-switch 224 16 > /tmp/mandatory224.csv
cmp /tmp/mandatory224.csv mass/mandatory224.csv
python3 mass/verify_switch.py /tmp/mandatory224.csv 16
```

[mandatory224.csv](mandatory224.csv) covers k = 16 through 224 with
leading 10 on the parent, suffix 8156, and immediate rejection of the
parent. The traversal found 188,885,566 repairs that passed their first
new tick. Every one was rejected by horizon 256. The independent forward
check reproduced counts and maxima through 123 and verified every
displayed witness. [Delay223.lean](Delay223.lean) certifies the width-223
example surviving through 255 and failing at 256. The new exhaustive
counts and upper bound through 224 are computational evidence.
