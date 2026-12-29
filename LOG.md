# Work log (append only)

## 2026-10-22
- Surveyed what is proven (Jen 1986: two columns cannot both be periodic; single column open). No accepted proof of any of the three problems found.
- Brute force, `src/seeds.c`: every finite seed of width 2..20 and all 2^23 seeds of width 24, 2400 steps, tail 900..2400, periods up to 600,
  every column inside the seed. Result: zero eventually periodic columns. Detector validated on Rule 90 (finds hits).
- Observation: a periodicity contradiction cannot come from the rule alone (the all-zero configuration has a periodic center column).
  A boundary condition (finite seed / single cell) is required.
- SAT, `src/sat_period.py`: for seed half-width A, asks whether any seed makes column 0 satisfy c(t)=c(t+p) on [t0,T].
  Validated on Rule 90 (SAT, models re-simulated and verified). Rule 30, A=8, T=150, t0=20, p=1..12: UNSAT in about 2 s each.
- Scaling run `src/mint.py` (shortest T giving UNSAT, per A and p) started; result to be recorded here.

Status: no solution to any prize problem. Evidence only.

## 2026-10-22 (later)
- Unpruned scaling, t0=0, shortest UNSAT horizon T (p: T) at A=4: 1:6 2:7 3:10 4:11 6:14 8:18 12:18; A=8: 1:10 2:15 3:17 4:17 6:18 8:18 12:25;
  A=16: 1:18 2:26 3:24 4:26 6:30 8:32 12:33. Stopped before A=32.
- Banded encoding, implemented as exact backward-cone pruning (`prune=True` in `src/sat_period.py`): keep cell (t,i) only if |i| <= T-t,
  since nothing else can reach column 0 by time T. Not a relaxation. `src/compare_prune.py` checks it against the full encoding on
  144 Rule 30/Rule 90 instances: 0 mismatches, every SAT model re-simulated. Halves the clause count (A=32, T=120: 154675 -> 73887).
- A free-edge band (cells outside |i|<=w unconstrained) is NOT used: Rule 30 is left-permutive, so it is always satisfiable and says nothing.
- Period 2, pruned, t0=0 (`results/period2_minT.txt`): first UNSAT horizon T = 7, 15, 26, 41, 76 for A = 4, 8, 16, 32, 64
  (T-A = 3, 7, 10, 9, 12). A=64 took 143 s, the hard part is the instance just at the threshold. A=128 running.

## 2026-10-22 (cores)
- Correction: the earlier "UNSAT first appears near T = A" is mostly an artifact of the nonzero-seed clause: a seed bit at distance A cannot reach
  column 0 before time A, so for T < A it can hide the nonzero bit while everything relevant is zero. Only the offset T - A is informative.
- Minimal unsatisfiable subsets, `src/mus.py` (selector per cell update, per periodicity equation, and the nonzero clause; deletion-based, so
  irreducible but not necessarily minimum). Period 2.
  At slack horizon T=3A+8 (`results/mus_p2.txt`): |MUS| = 35, 42, 46, 65, 74, 226, 272, 221, 315, 477, 899 for A = 2,3,4,5,6,8,10,12,14,16,20.
  At the tight horizon T = first UNSAT (`results/mus_tight_p2.txt`): |MUS| = 41, 46, 51, 60, 74, 183, 206, 220, 279, 438, 793, 868
  for A = 2,3,4,5,6,8,10,12,14,16,20,24 (Tmin = 7,7,7,9,10,15,17,17,20,26,36,36).
- Reading: the core grows roughly with the cone area, not with a constant. No fixed-size local contradiction is visible for p=2.
  Caveat: a different MUS could be smaller; deletion order biases which one is found.

## 2026-10-22 (cores, periods 1, 3, 4)
- Same tight-horizon MUS analysis (`results/mus_tight_p{1,3,4}.txt`, A = 2..24).
- p=1: first UNSAT horizon is exactly T = A+2 for every A tested (2..24). |MUS| = 17, 25, 34, 47, 60, 86, 121, 162, 209, 262, 400, 534
  for A = 2,3,4,5,6,8,10,12,14,16,20,24 (roughly quadratic). Clean law, so a for-all-A statement ("no finite seed has a constant column on [0,A+2]") looks provable.
- p=3: Tmin = 6,10,10,10,14,17,17,19,24,24,32,32; |MUS| 35..772. p=4: Tmin = 7,8,11,13,14,17,19,20,24,26,36,36; |MUS| 43..906.
  Both are irregular, with plateaus (equal Tmin for consecutive A) and growing cores.
- All four periods: core size grows with A (about the cone area). No fixed-size local contradiction for any period tested.

## 2026-10-22 (ring test: is transient about 1.5 x period?)
- Rule 30 on rings of N cells. `src/ring.c`: exhaustive functional graph for N=3..24 (`results/ring_all.txt`), and the single-cell seed with Brent cycle detection for N=3..40
  (`results/ring_seed.txt`). Validated against a Python reference (seed N<=20 all match; exhaustive N=10 identical (t,p) histogram).
- Analysis `src/ring_analysis.py`, plot `results/ring_transient_vs_period.png`.
- Result: a cloud, and the ratio drifts. Exhaustive set: log t vs log p slope 0.30 (r=0.53). Weighted median t/p by decade of p:
  109 (p<10), 27, 3.6, 0.39, 0.072, 0.012 (p~1e5). Single seed N<=40: slope 0.78 (r=0.89), median t/p 0.05, max 68.
  The "t ~ 1.5 p" hypothesis is false on rings. (It was about the SAT horizon offset T-A on open lattices, a different quantity.)

## 2026-10-22 (offset table, fit, stop rule)
- `results/tmin_table.txt`: T-A for A = 2..16 (even), p = 1..16 (A = 18+ rows were too slow and were cancelled). Fit `src/tmin_fit.py`:
  offset = 0.23 + 1.17 p + 0.34 A, R^2 = 0.91, residual sd 1.8. The A coefficient is 9.6 standard errors from 0,
  so the offset is NOT independent of A (T_min is about 1.34 A + 1.17 p here). It also misses p=1, where T_min = A+2 exactly.
  Mean-over-A offset fits p^0.63 (r=0.991) as well as a line (r=0.988), so linear vs sublinear in p is undetermined.
- Verdict: the "offset about 1.5 p, independent of A" idea does not hold. No clean law. Stop rule met (the ring test and this table were
  the two chances to find structure; neither did). Rule 30 work paused here. Nothing proved; everything above is evidence only.

## 2026-10-22 (Lean: period-1 theorem)
- `lean/ConstColumn.lean` (Lean 4.35.0, core only, no Mathlib): theorem `no_const_column`. For any configuration with finite support in [-A,A]
  that is nonzero, the center column is not constant on times 0..A+2, for every A. Matches the SAT result (first impossible horizon exactly A+2).
  Proof: constant 1 propagates an alternating pattern leftward until it hits the zero region; constant 0 makes the right neighbor column monotone,
  gives the recurrence y(k+2)(t) = y(k)(t+2) for the left columns, and forces the whole seed to vanish.
- Checks: compiles with no `sorry`; `#print axioms` shows only propext, Classical.choice, Quot.sound. No `native_decide`.
  Sanity examples in the file: the center column of the single cell is 1 1 0 1 1 1 0 0, and the bound is sharp for A=0.
- Scope: this is the period-1, finite-seed case only. It does not bear on Problem 1 for the single-cell pattern. Not re-checked by an independent kernel.

## 2026-10-22 (literature check on the period-1 theorem)
- NOT NEW. D. L. Condrey, "Finite Configurations Cannot Generate a Constant Trace in Rule 30", arXiv:2609.09431 (8 Sept 2026) proves that no column of a
  nonzero finite Rule 30 orbit is eventually constant, with the same sharp quantitative horizon (maximum constant prefix w+2 for support radius w).
  The ancillary files include a Lean file (Rule30ZeroTail.lean) and a `periodicity_bridge_probe.py`; I have not read them. Our `lean/ConstColumn.lean`
  is an independent re-derivation, not a new result. Do not present it as one.

## 2026-10-22 (originality assessment; read before claiming anything)
Prior art checked: Condrey, arXiv:2609.09431 (and its ancillary files, including a partial Lean file `Rule30ZeroTail.lean` that states it is not a full formalization
and does not contain the w+2 horizon bound); Jen 1986/1990 (at most one eventually periodic column); Kopra (width-two). Searches for other Lean formalizations found none
(a few web and GitHub queries only, not a survey; `dcondrey/rule30` returned 404 when checked).

Not original:
- Period 1 (constant column) for finite seeds, including the sharp w+2 horizon. Published by Condrey. Our `lean/ConstColumn.lean` is an independent re-derivation whose route
  is close to his forced-left-half argument. Public repo: keithadler/rule30-constant-column-lean (Apache-2.0), which says exactly this.
- Cone-of-influence pruning of the SAT encoding (standard). Ring transient/period study (standard, and the 1.5x hypothesis was false). Finite-seed brute-force scan.

Possibly new, unverified, modest:
1. Exact first-UNSAT horizons T(A,p) from SAT: p=2..16 for A<=16, p=2 for A up to 64 (`results/tmin_table.txt`, `results/period2_minT.txt`). Condrey proves only that H(2,w) >= w grows at least linearly and says a structural account is open;
   his code has no SAT and no table. CAVEAT: our runs require periodicity from time 0 (no pre-period), so they lower-bound his H(p,w) (eventually periodic) and are not the same quantity. Rerun with a pre-period before sharing.
2. Minimal-unsatisfiable-core diagnostic for "is there a fixed-size local contradiction": cores grow with the cone area for p=1..4 (`results/mus_*.txt`). Deletion-based, so irreducible but not proven minimum. No prior use on Rule 30 found, but the search was shallow.
3. Methodological: the nonzero-seed clause creates a fake threshold near T=A. Not a result.

Not shared publicly: items 1 and 2 (not part of the Lean proof; item 1 not yet comparable). Nothing here bears on Prize Problem 1; every nonconstant eventual period remains open.

## 2026-10-22 (period-2 exact horizons for every width 2..56)
`results/p2_all_A.txt`: first impossible horizon T for a period-2 center column from time 0 (pruned SAT, seed support in [-A,A]); the longest such prefix is T values.
A: T = 2:7 3:7 4:7 5:9 6:10 7:10 8:15 9..13:17 14:20 15:22 16..18:26 19..28:36 29:38 30:39 31:40 32:41 33:42 34:42 35:43 36:45 37:46 38:48 39:49 40:49 41:51 42:52 43:52 44:54 45:57 46:57 47:59 48:60 49:60 50:60 51:63 52:63 53:64 54:66 55:68 56:68.
- T is nondecreasing in A (as it must be), a staircase with one long plateau (36 for A=19..28).
- For A>=29, T-A runs 9,9,9,9,9,8,8,9,9,10,10,9,10,10,9,10,12,11,12,12,11,10,12,11,11,12,13,12: slowly growing, roughly 9 to 12 by A=56.
- Reading, with caveats: consistent with Condrey's stated lower bound H(2,w) >= w and close to it (within about 12 up to w=56). Not a law: the slow growth of the offset and the plateau are unexplained,
  and the data assumes periodicity from time 0 (no pre-period), so it lower-bounds his eventually-periodic quantity. Evidence only.

## 2026-10-22 (period 2 with a pre-period)
`results/p2_preperiod.txt`: first impossible horizon T when the center column must be period-2 only on [t0, T] (nothing required before t0), t0 = 5, 10, 20, widths A = 2..40.
Side by side with t0 = 0 (T, tail length T - t0 in the text below):
- A=40: t0=0: 49, t0=5: 49, t0=10: 55, t0=20: 61.   A=32: 41, 41, 49, 53.   A=20: 36, 36, 38, 46.   A=8: 15, 19, 22, 36.   A=2: 7, 10, 15, 24.
- For A >= 32 the t0=5 horizon equals the t0=0 horizon (checked A=32..40 except 37, which is +1): a pre-period of 5 does not change the answer at larger widths. For small A it matters a lot (A=8: 15 -> 19).
- Larger pre-periods push the horizon out, by about 0 to 12 at A=40 for t0=10 and 20, so the periodic tail needed to force a contradiction is roughly 40 to 49 steps at A=40, about the same order as the width.
- So the t0=0 data in `p2_all_A.txt` is a fair proxy for the "eventually periodic" quantity at moderate pre-periods, but a general t0 (the real "eventually") is not covered. Evidence only; no law found.
Per the owner, none of this is being sent to Condrey. Repo log only.

## 2026-10-22 (forced left halves for period-1 and period-2 traces)
Method (`src/forced.c`, `src/forced_run.py`): Rule 30 is left-permutive, so for a prescribed center trace and a right half x_1..x_r there is exactly one left half (cell x_{-k} first affects the center at time k, so each cell is
forced one at a time). A seed truncated at left radius r keeps the trace for exactly as many steps as the depth of the first forced one beyond r; this is the horizon. Same viewpoint as Condrey's fiber classification.
Validation: (1) period-1 traces reproduce horizon r+2 and Condrey's extremizer counts (2^r for even r, 2^r - 1 for odd r), r = 2..14. (2) period-2 horizons for r = 2..22 equal the SAT first-UNSAT horizons exactly
(7,7,7,9,10,10,15,17,17,17,17,17,20,22,26,26,26,36,36,36,36), by an independent method.
Results (`results/forced_p2_extremizers.txt`, `results/forced_tails_p2.txt`):
- Extremizer counts for period 2 are irregular at small r (1,1,2,7,11,67,3,1,2,4,7,909,504 for r = 2..14) but double with each width inside a plateau: 101, 203, 406 (r = 16,17,18); 6376, 12762, 25520, 51044 (r = 19..22).
  Extremizers have small right halves; the horizon is the end of a long zero gap in the forced left half. Example: trace 0101.., right half a single 1 at x_6 has forced left half 1(000000)^infinity, spatially periodic with period 7 (checked to depth 400).
- Tails: for the constant traces EVERY right half (r = 12) gives an eventually period-2 left tail (Condrey's alternating tails). For the period-2 traces only some right halves do: about 2.4% at r = 12 and again at r = 16 (1603 of 65536),
  always with tail period 7, 14 or 28 (window: depths 150..300, period <= 64), so at least that fraction. Generic right halves show no period <= 800 up to depth 1600.
Reading, with caveats: period-2 traces have exceptional fibers with spatially periodic left tails (period 7 times a power of 2), a positive fraction at these widths; the rest look aperiodic. All have infinitely many ones, so they do not
give a finite seed, consistent with period-2 exclusion. This is NOT a proof, and the "generic" left halves are unclassified. I have not searched the literature for the period-7 structure; check before claiming novelty.

## 2026-10-22 (the period-7 tails explained; "every tail is 7*2^j" is FALSE)
Scan `src/tails_scan.py` (`results/tails_scan_w10.txt`): forced left halves for the period-2 traces, depths 750..1500, tail period <= 700. About 2.9% of right halves have a periodic tail
(w=12: 118 + 110 of 4096 per trace; w=14: 485 / 453 of 16384; w=16: 1917 / 1751 of 65536). Tail periods: 7, 14, 28, and, from w=14, also 155 (1 right half at w=14, 5 and 3 at w=16). So not every periodic tail is 7*2^j.
Explanation (checked by direct simulation, not proved): the tail row is a Rule 30 state that settles onto a short cycle of the ring of the tail's spatial period.
- Period 7: the tail state lies ON a length-4 cycle of Rule 30 on the 7-ring (the ring-7 cycles are 1 of length 1, 7 of length 4, 1 of length 63). Some site of such a cycle alternates 0,1,0,1, which is exactly the alternating center trace.
- Periods 14 and 28: the tail state is a transient preimage of that same length-4 cycle (transients 3..95, cycle always 4). So 14 and 28 are not new backgrounds; they are 7-ether in disguise.
- Period 155: the tail state is on a length-10 cycle of the 155-ring (returns only after 10 steps, 5 sites alternate, row weights 68/88). A second, different periodic background (ether) with an alternating site.
- Exhaustive ring search (`src/ringcyc.c`, `results/ring_alternating_cycles.txt`, N = 2..24): the only cycles with an alternating site are the seven length-4 cycles at N = 7 (and their repeats at N = 14, 21). So any other ether has spatial period > 24 (155 is one).
So the picture: the forced left half of a period-2 trace is either chaotic-looking (about 97%) or settles into a periodic Rule 30 background that carries an alternating site. How many such backgrounds exist is open here (found: 7-ether, 155-ether).
Literature (shallow, one search): arXiv 2503.19572 ("Spin models from nonlinear cellular automata") tabulates Rule 30 ring orbit periods and lists time periods 63, 4, 1 for L=7, consistent with the ring-7 cycles above. I found nothing connecting these cycles to forced left halves or to Prize Problem 1 or Condrey's period-2 case.
Do NOT claim novelty. The new-looking bit is the link (alternating-trace left tails = short ring cycles with an alternating site); it is simple enough that it may well be known.

## 2026-10-22 (is the landing ring a function of the tail period P?)
`src/landing.py`, `results/landing.txt`: 29,000+ periodic tails (period-2 traces, right-half widths 12, 14, 16, 18), each run on the ring of its spatial period P to see where it lands:
  P=7   -> (min spatial period q=7,   cycle length m=4):  6593 tails, transient 0..1
  P=14  -> (q=7,   m=4): 6806 tails, transient 2..10
  P=28  -> (q=7,   m=4): 5722 tails, transient 11..124
  P=155 -> (q=155, m=10):  44 tails, transient 0
So, on this data, (q, m) IS a function of P, with q dividing P: P in {7,14,28} all land on the 7-ether (the length-4 cycle on the 7-ring), P=155 lands on the 155-ether (length 10). The transient bands for 7, 14, 28 are disjoint and increasing:
the tail's spatial period doubles as it sits further from the cycle, as expected of preimages of a periodic state under a left-permutive rule. Limits: only four values of P occur, so "a function of P for every P" is not tested beyond them; the P-free statement
that holds on all of these tails is "the landing cycle has an alternating site" (earlier check, 4,884 tails; the 7- and 155-ether cycles both verified to have one). Nothing here covers the ~97% of right halves whose left tails are not periodic. No period-84 tail
appears in the local scan through w=23 even though a period-84 alternating-site cycle exists on the 84-ring (SAT, P<=200); its SAT 'reach' at depth 320 breaks later, so it is not a real tail so far.

## 2026-10-22 (conjecture, with cloud counts so far)
Conjecture (evidence only, NOT proved): every eventually periodic left tail of the forced left half of a period-2 trace (0101.. or 1010..) is a state that settles onto one of exactly two Rule 30 periodic backgrounds:
the 7-ether (the length-4 cycles on the 7-ring; tails of spatial period 7, 14 or 28, the latter two being transient preimages) or the 155-ether (a length-10 cycle on the 155-ring; tails of period 155).
Both are alternating-site cycles (some site flips 0,1,0,1 on the cycle), which is what makes the center trace alternate.
Evidence:
- Local bitsliced scan, widths 12..23 (`results/tails64_w17_24.txt`, `results/tails_classify.txt`, `results/landing.txt`): only periods 7, 14, 28, 155; every one lands on an alternating-site cycle; (q, m) is a function of P on the data.
- RunPod run (`cloud/`, 11 pods, GPU-class pods used only for their vCPUs; partial coverage when this was written, 26 min in): width 27 about 95% of chunks and width 28 about 70%, roughly 15 million periodic tails in all. Periods seen: 7, 14, 28, 155 only (155 about 0.2% of tails).
- SAT search for alternating-site backgrounds (`src/ether_sat.py`, `results/ether_sat_5_30.txt`, `results/ether_sat_31_200.txt`, and the P=201..320 jobs on the pods): only the 7-ring (cycle 4), 84-ring (cycle 6) and 155-ring (cycle 10), for even cycle lengths up to 40 (up to 16 for P<=30).
  The 84-ether is NOT a real tail: its SAT 'reach' at depth 320 breaks later, and the depth-700 reach checks (`src/reach2.py`) were UNSAT for (tr2,w22), (tr2,w24), (tr3,w22).
Not covered: the ~97% of right halves whose left tail is not periodic, cycle lengths above 40, ring sizes above 320, widths above 28. No bearing on Prize Problem 1 or on excluding finite seeds for period 2. Final counts will be added when the pods finish.

## 2026-10-22 (CORRECTION: the "two ethers" conjecture is false; a third background, period 728)
The 97% "non-periodic" tails were not all non-periodic: my detector only looked for periods <= 700 (cloud runs: N=1500 depths, window 750..1500). `src/generic_tails.py` sampled right halves without a flagged tail and found a few with a very low
compression ratio; they have an EXACT periodic tail of spatial period 728 (holds from depth 41 to 3500, 4.8 periods). Rescans with a wider detector (`forced64 T`, N=3000, start 1000, maxp 1500; and N=6000, start 2000, maxp 3500):
  w=12: 3.9% of right halves have a periodic tail; periods {7, 14, 28, 728} (tr2: 49/36/33/42)
  w=14: 3.9%; {7,14,28,155,728}  (tr2: 165/169/150/1/151)      w=16: 3.8%; {7,14,28,155,728} (tr2: 691/628/594/5/577)      w=18 (N=3000): 9702 tails (tr2) {7:2790, 14:2458, 28:2316, 155:20, 728:2118}
The 728 family is about as common as the 7 family. No other period up to 3500 at widths <= 16 (depth 6000).
The 728 tail lands on its own background: ring-728, transient 0, cycle length 14, 7 alternating sites (spacing 104), row weights alternating 342/389, minimal spatial period 728.
Backgrounds so far: (P, cycle length) = (7, 4), (155, 10), (728, 14); also (84, 6) exists on the 84-ring but is never a real tail (depth-700 SAT reach UNSAT for tr2 w22, w24, tr3 w22, w24).
Therefore the earlier statement "exactly two ethers, 7 and 155" and all counts that excluded 728 are superseded; the SAT ether search (P <= 320) could not have seen P=728. The corrected conjecture would be "periodic tails land on one of a small
family of alternating-site backgrounds (7, 155, 728, ...)" with the family unbounded in what we have checked, so this remains a pattern, not a classification.
Of the tails with no periodic tail at all (~96%): sampled (w=14, 2400 right halves): density of ones 0.500 (sd 0.015, binomial), incompressible (zlib ratio ~1.07), essentially no ether domains (period-7 windows in ~0.1% of depths). They look random.
Cloud run, stopped at 34 min / about $4.4 of the $28.82 (balance after: $24.40) because the scan design had the 700-period blind spot and the pods ran ~8x slower per job than this Mac; all 11 pods deleted; the saved partial results are in `results/cloud/` (SUMMARY.txt).
It did finish: 120/120 ring-size SAT searches P=201..320 (no new alternating-site backgrounds), 4 of 6 depth-700 period-84 checks (all UNSAT), tails w=27 (63/64 and 62/64 chunks), w=28 (101/128 and 109/128), w=29 (23-24/256), horizons r=33 (60/64 chunks each; best 42 for tr3).
Those tail counts only cover periods <= 700, so they miss the 728 family. Lesson recorded: when a conjecture says "only these", test the detector's limits before counting.

## 2026-10-22 (the family of traveling backgrounds; family search local + cloud)
Structure found by computing each background's space-time symmetries (`src/travel_sat.py`): the larger ones are TRAVELING patterns, F^tau(x) = x shifted by s, on a ring of size P = k*d, with k alternating sites spaced d apart:
  84  = 6 x 14  (tau=1, shift -14 per step; cycle 6)     155 = 5 x 31 (tau=2, shift -31 per 2 steps; cycle 10)     728 = 7 x 104 (tau=2, shift -3*104 per 2 steps; cycle 14)     7 (static; tau=4, shift 0; cycle 4).
Row weights: 84: constant 43; 155: alternating 68/88; 728: alternating 342/389 (density about 0.50).
SAT search for traveling alternating-site backgrounds with shift a multiple of d (exact: minimal period P, site 0 alternates over the whole cycle, every hit re-verified by simulation), tau in {1,2}:
- local, d = 2..160, k = 2..12 (`results/travel_sat_d160_k12_p*.txt`): exactly 84, 155, 728 (84 appears twice as the same state).
- RunPod, d = 161..300 with k = 2..12, and d = 2..160 with k = 13..16 (4,352 jobs, all finished, `results/cloud3/`): NO new backgrounds.
So within that family the list {84, 155, 728} looks complete, and with the static 7-ether the periodic tails seen are all explained by {7, 155, 728} (84 is never a tail). Limits: tau only 1 and 2 (plus 4 for the 7-ether), shifts only multiples of d, k <= 12 for d > 160, k <= 16 for d <= 160, nothing beyond.
Wide tail scan (`results/tails_wide_w19_24.txt`, N=3000, periods up to 1500): widths 19..24, 3.3% to 3.7% of right halves have periodic tails, periods {7, 14, 28, 155, 728} only; at width 24, about 610k (tr2) and 549k (tr3) tails.
Two RunPod incidents: the first batch of five pods disappeared mid-run (removed by something other than my kill timer; another session's perft6-* pods appeared on the account), so I now copy results off the pods every 3 minutes (`cloud/collect3.py`).
All r30-* pods deleted afterward. Still no bearing on Prize Problem 1.

## 2026-10-22 (routes to a proof: zero runs; and why 7, 84, 155, 728)
Hint from Keith: the block sizes d look like (1 + r + r^2) times a power of 2: d = 7 (r=2), 28 or 14 (r=2), 31 (r=5), 104 = 8*13 (r=3); P itself: 84 = 4*21 (r=4), 728 = 8*91 (r=9). 39 of the integers <= 300 have that form (13%), all 5 found d values do (chance ~4e-5), but the family was fixed after seeing the data
and it is not sufficient: 34 other members <= 300 give no background in the searches. Necessary-looking, not generating.
Exact shift-register classification (the OR makes the register non-invertible, so each delay has only a handful of cycles):
- tau=1 backward delays D = 2..29 (`src/nlfsr.c`, results/nlfsr_tau1_D2_26.txt): the ONLY alternating-site background is (D=14, ring 84). Forward shifts 2..27 (`src/nlfsr_fwd.c`): none.
- tau=2 (F^2, `src/nlfsr2.c`, `src/nlfsr2_check.py`; formula F^2(x)(i) = e^(a|b)^((a^(b|c))|(b^(c|d))) verified by brute force), D = 3..34: ring 84 at D=28, ring 155 at D=31 (two cycles, both ring 155), nothing else. D=31..34 were run on RunPod pods with 100-125 GB RAM (results/cloud5/).
- 728 needs delay 312 (tau=2) or tau=4 shift 104 on a 108-cell register, out of reach of this method.
- Cloud extended family search (`results/cloud4/`, about 6,200 of 13,951 jobs when written: all P <= 2000, k <= 16, tau in 1,2,3,4,5,6,8): only 84, 155, 728, each found again at several tau (e.g. 155 at tau 4, 6, 8; 728 at tau 2, 4).
Zero runs in the forced left halves (period-2 traces) (`forced64 Z`, `forced64 G`):
- Deep in the left half (depth 800+, w=16, 26M runs) zero-run lengths are geometric: 49.9%, 25.2%, 12.4%, 6.4%, 3.1%, ... exactly like random bits; longest run 25 (about log2 of the sample size).
- BUT right beyond the seed edge the gap before the next forced 1 has a hard cutoff, far below the random expectation (~r): longest gap r=14: 6, r=18: 8, r=22: 14 (the 3-4% periodic-tail seeds create a shoulder), and 9..13 for r up to 56 from the exact SAT table. So H(2,w) - w looks like about 2*log2(w) + c, not like w.
- This is not special to alternating traces: for other targets (period 3, 4, 5 and three random traces) the longest gap is also small (2..16 at r = 12..20), longest for alternating. So the 'finite seed cannot follow a long target trace past its own radius' behaviour is general; periodic targets are merely the longest.
Reading: a proof that H_p(w) < infinity for every p and w would exclude exactly-periodic traces for ALL finite seeds (and, applied to the row at time t0, eventually periodic ones: Problem 1). The data say H_p(w) - w grows like log w, but nothing here proves it. Related literature to read: Rowland, 'Local nested structure in rule 30' (period-doubling of the left diagonals, which would give a natural log).

## 2026-10-22 (cloud TP run was only 45% complete; next wave launched)
The extended family search (`results/cloud4/`) stopped at the pods' 70 minute limit with 6,292 of 13,951 jobs done (45%, a random subset because jobs were shuffled; at least one job finished for 1,959 of 1,993 ring sizes, but only about 45% of the tau values per ring size).
So its statement "only 84, 155, 728" holds for the part that ran, not for the whole grid. All pods of that wave were deleted.
New rolling-memory code (`src/forced64r.c`, O(N) memory per call, output identical to `forced64` on every test, 4x faster even on one Mac core: N=3000, w=18 in 16 s vs 65 s). Wave 6 on RunPod (`cloud/dispatch6.py`): tails scan widths 27..30 (N=3000, depth window 1000..3000, periods <= 1500, any period outside 7/14/28/155/728 is listed with its right half)
and gap statistics (G mode) for r = 28..34; results copied to `results/cloud6/` every 3 minutes.

## 2026-10-22 (attempt to prove a finite gap bound; first wave-6 results)
Literature used: E. Rowland, "Local nested structure in rule 30", Complex Systems 16 (2006) 239-258 (read in full text). Rule 30 is left-bijective: a row with a white right tail has a UNIQUE predecessor with a white right tail, so a finite seed has a unique infinite 'rightful history' whose
left tails are eventually periodic (Prop. 1, Fig. 4); columns of the sheared rule (= diagonals of rule 30 parallel to the right edge) are periodic with period lengths dividing 2*lcm(previous two) (Lemma 2, right edge: 1,2,2,4,8,8,16,...); the left diagonals show period doubling (Prop. 2, Wolfram's observation, via Jen's Theorem 4).
Computed here: the unique past of the single seed has left-tail periods 1, 3, 3, 6, 6, 6, ..., 12, 12, 12, ..., 24 (3*2^j) for 1..40 steps back; so every finite seed's past carries periodic 'background' tails, as the forced-left-half tails do for alternating traces. (Different family: the history's tails are 3*2^j; the alternating-trace backgrounds are 7, 155, 728.)
Why this does not yet give a proof: the center column cuts across the left-edge-parallel diagonals; at time t it sits on diagonal t + a (a = depth of the seed's left edge) and samples each diagonal once, so periodicity of a diagonal gives no repetition inside the range that matters.
Heuristic only: the number of doubling events among diagonals up to index ~w is ~log2(w), and each can constrain the trace only for a bounded number of steps, which would give gap about c*log2(w); our fits H(2,w) - w = 3, 7, 10, 9, 12 for w = 4, 8, 16, 32, 64 (about 2*log2 w) are consistent with that picture. NOT a proof.
What a proof needs: (1) Rowland's Prop. 2 for arbitrary finite seeds (he treats the single seed), (2) a lemma linking the doubling structure to the center trace beyond time w. Neither is in hand.
Wave 6 on RunPod (results/cloud6, partial; pods still running when written): tails widths 27 and 28 complete for both traces, w=29 about 60%: only periods 7, 14, 28, 155, 728 (tens of millions of tails, depth window 1000..3000, periods <= 1500); no other period. Gap statistics: longest gap beyond the seed edge = 8 (r=28), 9 (r=29..33, partial), i.e. nearly flat, consistent with the SAT horizon table (T - A = 9 for A = 29..33).

## 2026-10-22 (end of the RunPod work)
Stopped by the owner: all r30-* pods deleted, spend rate 0, balance about $10.66; the other session's perft6-* pods were no longer on the account either. Final wave-6 numbers are in `results/cloud6/SUMMARY.txt`.
Honest status: no progress toward any prize problem; the runs add samples of the same pattern (periodic left tails only at periods 7, 14, 28, 155, 728; longest gap beyond the seed edge about 8 to 9 up to r about 33). More compute will not turn this into a proof.
Real products: Lean proof of the period-1 horizon (a re-derivation of Condrey), exact period-2 horizon tables, the background family and its shift-register classification (tau 1 and 2, small delays), the gap-cutoff observation. Possible next step is theory only: Rowland's period doubling for arbitrary finite seeds linked to the center trace.

## 2026-10-22 (the flat-gap lead: what it would imply, and two new tests)
Key lemma (conjecture, supported by data, NOT proved): for every period p there is a finite g(p, r) (apparently bounded in r) such that no finite seed of radius r has a p-periodic center trace on times 0 .. r + g(p, r).
If it holds for all p, it excludes exactly periodic traces for every finite seed; applied to the row at time t0 of the single seed (a finite seed of radius t0) it excludes eventually periodic columns: that is Prize Problem 1 (the lemma is equivalent in spirit to Condrey's and Kopra's open question). Evidence so far:
- period 2: longest gap beyond the seed edge 8 at r=28, 9 for r=29..33 (11 billion samples), 9..13 from the exact SAT table to r=56.
- other periods (`forced64 G` with TRACE, all primitive words with p <= 6, r = 14..22): the longest gap is 1..15 and does NOT grow with r (e.g. 001: 10, 8, 6, 7, 5; 00101: 3, 8, 6, 10, 8; 011111: 2, 2, 3, 1, 4); random targets are even shorter.
- Mechanism hint: across ALL 2^r right halves the 10 forced cells just beyond the edge (depths r+1..r+10) take only 44, 58, 74 distinct patterns (r = 12, 14, 16; trace 0101) and 48, 63, 74 (trace 1010) out of 1024: a huge compression, which is what forbids long zero runs there.
  They are NOT a function of the last s bits of R for s <= 8 (up to 73 patterns per class), so the dependence is not a local rule at the right edge. Working guess (untested): the right half, driven by a periodic boundary, settles into columns with few possible periodic behaviors (Jen, Rowland Lemma 2).
Caveats: p <= 6 and r <= 22 for the multi-period test, r <= 33 for period 2; bounded vs slowly growing is not decided by this data; flat statistics at these sizes have fooled people before; a proof is the missing piece, and the lemma is as hard as the known open question.
Next steps worth doing: (1) periods 7..10 at r <= 24; (2) count distinct edge patterns as r grows and explain the growth law; (3) study the right half's eventual column periodicity under a periodic left boundary; (4) state the lemma exactly in Lean.

## 2026-10-22 (steps 1-4 on the finite-gap lead)
1. More periods: all primitive periodic target traces of period 7..10 (18, 30, 56, 99 words), widths r = 14, 16, 18, 20: the largest gap over ALL words is 9 (p=7), 13 (p=8), 14 (p=9), 16 (p=10); mean about 6; it does not grow with r (p=7: 9, 9, 9, 8; p=10: 16, 14, 12, 13). So the gap looks bounded in r with a slowly increasing dependence on p.
2. Edge patterns (`forced64 Q`): number N(r, W) of distinct patterns of the W forced cells at depths r+1..r+W over all nonzero right halves, trace 0101 / 1010, r = 8..22 (even): W=6: 12/11 .. 45/47; W=10: 24/25 .. 126/140; W=14: 40/42 .. 212/239; W=18: 55/59 .. 320/359.
   Growth in r about r^1.3 (W=6) to r^1.7 (W=18); far below 2^W and 2^r. The pattern is NOT a function of R's last s bits (s <= 8), nor of the right half's first columns alone (col1..col3 over the window: up to 7 patterns per class).
   It IS determined by: the last 8 forced cells inside the seed (depths r-7..r) together with columns 1 and 2 of the right region over the window (r=12, W=12: 145 classes for 60 patterns, exactly determining). So the continuation beyond the seed edge depends only on local windows.
3. Right half under the periodic boundary (`src/rightcols.c`): column 1 and 2 have eventual period (<= 64) in only about 6% of right halves (period 4: 2.9%, 14: 2.2%, 36: 0.4%, 10: 0.015%); about 94% have no period <= 64 in 800 steps. So the compression in item 2 is NOT because the right half settles into a few periodic column behaviors: that guess is refuted. Mechanism still unexplained.
4. Lean (`lean/Reduction.lean`, imports `ConstColumn`, `lake build Reduction`): formal statements and proofs of
   - `GapLemma` (for each period p a G such that no nonzero finite seed of radius r has a p-periodic center trace on times 0..r+G),
   - `gap_gives_problem1 : GapLemma -> Problem1NonPeriodic` (proved; axioms propext, Quot.sound only), via `FiniteNeverPeriodic` and the facts that the single cell's row at time t0 is finite (radius t0) and nonzero (left edge cell at -t0 is black),
   - `gap_period_one`: the period-1 case of GapLemma holds with G = 1 (from `no_const_column`).
   The reduction is easy and certainly known in spirit; its value is that the statement is now exact and machine-checked. GapLemma itself is open for every p >= 2.

## 2026-10-23 (CORRECTION to the "flat gap" claim)
The exact SAT table and the cloud brute force agree: the period-2 longest gap is 8-9 for w = 28..37 but then rises slowly: 10 at w=38, 39, 41, 42, 44; 12 at w=45, 47, 48, 51, 54, 56; 13 at w=55 (cloud G: r=38 gives 10). That is about 2*log2(w), NOT flat/bounded.
Consequences: (1) every public statement must say 'grows very slowly', not 'stays flat'; (2) the Lean `GapLemma` in lean/Reduction.lean asserts ONE G for all radii r; the data suggest that exact statement is false (the gap keeps growing, slowly), so it should be replaced by the weaker, still open, statement
that every finite seed eventually deviates (`FiniteNeverPeriodic`, equivalent in content to Condrey's open question) together with a log-growth conjecture: gap(w) <= C * log2(w). The reduction theorems `finite_never_periodic_gives_problem1` and `gap_gives_problem1` stay valid but `GapLemma` should not be presented as supported by the data.

## 2026-10-23 (is the small gap special to Rule 30? comparison with the other quiescent left-permutive rules)
`src/forced64g.c` (generic f = l XOR g(c,r) with g(0,0)=0; the Rule 30 column reproduces all earlier numbers exactly). Longest gap beyond the seed edge, r=12, 8 rules (Wolfram codes 30, 60, 90, 120, 150, 180, 210, 240), 8 target patterns ('inf' = some finite seed follows the pattern forever):
 rule 30: zero 1, one 2, 01: 5, 10: 4, 001: 5, 011: 6, 0001: 8, 00101: 4
 rule 60: inf inf inf inf 2 1 inf 1 | rule 90: inf 1 1 2 1 1 3 1 | rule 120: inf 10 5 4 8 5 3 6 | rule 150: inf inf 1 1 1 1 1 1 | rule 180: inf 2 1 2 2 1 3 1 | rule 210: inf 1 1 2 1 2 3 2 | rule 240 (shift): inf 1 1 2 2 1 3 2
Finding: a small gap for NON-constant periodic targets is generic: every one of these rules, including trivial ones (pure shift), gives gaps of 1 to 10 for the alternating and period 3 to 5 targets. What is special to Rule 30 is that even the CONSTANT targets (zero, one) have finite gaps (Condrey's theorem); in all the other rules some finite seed follows the zero pattern forever (inf).
So the slow-growth observation is much less diagnostic for Rule 30 than I had implied: it is not evidence of a hidden structure unique to Rule 30. Rule 30's gaps are somewhat larger than the trivial rules' (5-10 vs 1-3 at r=10..18 for 01), but I did not compare growth rates beyond r=18 for other rules.
Implication for what has been said publicly: the X post's claims remain accurate as stated (a measurement, not a proof), but a short update is warranted: 'other simple rules also show small gaps, so this may be generic rather than special to Rule 30'.

## 2026-10-23 (gap vs width for other rules, r = 14..26)
Longest gap, per rule and target, r = 14, 18, 20, 22, 24, 26:
 rule 30  : 01: 6 8 15 13 11 9 | 10: 5 7 16 14 12 10 | 001: 10 6 7 5 5 7 | 011: 7 9 12 10 8 6 | 00101: 3 6 10 8 6 10
 rule 120 : 01: 5 5 3 7 5 5   | 10: 6 4 4 6 6 4   | 001: 6 5 6 4 5 6   | 011: 3 6 5 5 6 5   | 00101: 4 5 4 4 4 3
 rule 180 : 01: 1 1 1 1 1 1 | 00101: 1 1 2 1 3 1 ; rule 210: 01: 3 1 3 1 1 3 | 00101: 3 4 2 2 2 1 ; rule 90: 01: 3 1 3 1 1 3 | 00101: 1 1 1 1 3 1
Reading: Rule 30's gaps are larger than the others' (up to 16 versus 7 for rule 120 and 3 for 90/180/210) and irregular (they rise and fall, matching the staircase of the exact table); rule 120 is flat around 5; the linear/trivial rules stay at 1 to 3.
So Rule 30 has a larger and more structured gap than the generic baseline, but its growth with r is NOT cleanly distinguishable from the others at r <= 26. Whether the slow growth (9 to 13 over r = 30..56) is specific to Rule 30 is open.

## 2026-10-23 (RunPod wave 7 finished and shut down)
All r30-* pods deleted, spend rate 0, balance $6.56. Final numbers in `results/cloud7/SUMMARY.txt`. Brute force over ALL right halves, both alternating traces: r=36: gap 9 (1.4e11 seeds), r=37: 9 (2.7e11), r=38: 10 (98% of chunks done, 5.4e11 seeds). Other targets (periods 3..10 and random) at r = 24..30: largest gap 14, 13, 12, 11 (partial coverage; 17 to 37 patterns per width).
Reading: period 2 matches the exact SAT table (9, 9, 10); beyond r=37 it begins to rise slowly.

## 2026-10-23: PUBLIC REPO https://github.com/keithadler/rule30-seed-gap (Apache-2.0) published at the owner's request; working repo keithadler/rule30 was private at the time and has since been made public.

## 2026-11-21 (period 2: attempt at a proof; one-sided reduction, right-side language, one Lean lemma; NO proof)
Code in `p2/`, Lean in `lean/Period2.lean`. Phase 0 means the center column is 0,1,0,1,... from time 0; y = column 1, e(s) = y(2s).
1. Exact reformulation. With column 0 fixed, the left half-plane evolves on its own (boundary = column 0). An alternating center column is equivalent to:
   (R1) x_t(-1) = 1 at odd t; at even t, y(t) = not x_t(-1), no condition on the left. The right side adds (R2) e has no two consecutive ones (y(2s)=1 forces y(2s+1)=1, y(2s+2)=0).
   Sideways formulas (hand-derived, then machine-checked in item 5): column -1 = (not e(s), 1), column -2 = (e(s), e(s+1)), column -3 = (not e(s+1), not e(s+1)), column -4 = (e(s)e(s+1) = 0, e(s+2)) at times (2s, 2s+1).
2. Left halves compatible with R1+R2 for A steps are counted exactly by Fibonacci numbers (1,2,2,3,3,5,5,8,8,13,... for A = 0,1,2,...; `p2/onesided.c`): the forced left half is a bijective image of the no-11 words e.
   So an exhaustive search over left halves costs about 1.27^A, not 2^A.
3. One-sided relaxation (R1+R2 only, right half ignored), `p2/onesided.c`, A <= 56: first-fail horizon T1(A) = 8, 18, 26, 38, 45, 57, 70, 75, 82 at A = 1, 8, 16, 19, 30, 40, 43, 48, 54. T1 >= the SAT horizon, as it must be, and the excess over A grows (7, 10, 19, 27, 28):
   about what independent coin-flip checks over 1.27^A candidates would give. The gap histogram at A = 55, 56 decays geometrically with no cutoff. So the left side alone has no small-gap structure; the small two-sided gap comes from the right side.
4. Right-side language (`p2/rightlang.c` brute force to length 13, `p2/rightlang_sat.py` SAT to length 30; the two agree): number of words e of length n that some right half can produce (phase 0):
   2 3 5 8 12 17 25 36 50 68 91 119 156 199 251 316 393 487 596 721 875 1054 1255 1493 1780 2111 2483 2904 3378 3908. Fibonacci would be 2 3 5 8 13 21 ...; the growth ratio falls from 1.31 (n=13) to 1.157 (n=30) and is still falling.
   The language is factorial (checked). Zero runs are at most 4 long. It has 237 minimal forbidden words up to length 30 (11, 00000, 101001, 0100101, 010010001, ...), with new ones at every length from 9 on, so it is not given by finitely many forbidden patterns.
   Whether the growth is subexponential (zero entropy) or exponential with a small base is NOT decided by n <= 30.
   With the right width unconstrained, the longest zero run in the forced left half after a left edge at A (words of length 30, `p2/forced.py`): 6, 8, 9, 14, 10 at A = 1, 8, 16, 20, 22 and 7 to 9 for A = 26..44.
5. Lean (`lean/Period2.lean`, core only, `lake build Period2`, axioms: propext): `alt_forces_col4`: if the center column is 0,1,0,1,0 on times t..t+4 then column -4 is 0 at time t. A structural lemma only.
6. SAT horizons past 56 (CaDiCaL, `src/mint.py`, run in progress when written): A:T = 57:68 58:69 59:69 60:70 61:74 62:74 63:76 64:76 65:76 66:81 67:81 68:81 (gap up to 15 at A = 66; 64:76 matches `results/period2_minT.txt`).
What was tried for a proof and why it stopped: (a) forced cells on the left that would contradict a finite seed: only finitely deep ones found (column -4), and the one-sided gap is unbounded, so no bounded-window argument exists on the left alone;
(b) left diagonals: each is eventually periodic with period a power of 2 for every finite seed (immediate from D_d(t+1) = D_{d-2}(t) xor (D_{d-1}(t) or D_d(t))), but column -1 samples each diagonal once, at birth;
(c) right diagonals: purely periodic, G_d(t+1) = G_d(t) xor (G_{d-1}(t) or G_{d-2}(t)), which forces x_{t-mP}(-mP) = c(t) for P the period of diagonal R+t; a contradiction would need periods below (t-A)/2, and they grow much faster.
Status: period 2 is NOT proved. The new handle is item 4: a proof would have to characterise the right-side language and show its words never force a finite left half.

## 2026-11-21 (period 2, continued: what the right side does in the long run; still NO proof)
`p2/rightsim.py` simulates the right half-plane with column 0 = 0,1,0,1,... and records e(s) = column 1 at time 2s, written as gaps between ones.
- Random right halves (40 runs, 900 double steps): after a short start-up the gaps are only 5 and 3, the 3s isolated. Distinct factors of e of length 12, 16, 20, 24 seen late in the runs: 36, 58, 78, 101 (about linear in the length).
- Finite right halves (width 0, 1, 20, 40, 40; 2500 double steps): the same. Runs of 5s separated by single 3s, run lengths 3 or more (3 is by far the commonest; up to 31 seen), with no sign of the 3s stopping.
  Width 0 or 1 starts 4,(2,5)^21,3,3 before settling. One random width-8 right half gave gap 2 (e = 1,0,1,0,...) for all 2500 double steps: a second stable behaviour.
- Left half forced by e = 5,5,5,... (`p2/forced.py`): spatially periodic with period 155, longest zero run 6. This is the 155 background of the earlier entries: an alternating column sits inside it.
- One 3 among the 5s: the forced left half follows the 155 background up to the depth that 3 can reach, then departs and does not return to it within the window (depth 280). So the left half responds to each 3 chaotically.
Reading: an alternating center column is a column of the 155 background; the right side keeps it going with 3s at irregular times; the left half needed is a chaotic function of those times.
A proof of period 2 along this line would have to show that the 3s a finite seed produces never keep matching what its finite left half needs. That is a statement about Rule 30's chaotic part, the same kind of statement as Problem 1, and nothing found here controls it.
By Jen's theorem the 3s cannot stop (column 1 would become periodic), which is all that is proved about them.

## 2026-11-21 (period 2, third entry: sideways mega-check, merging test, the strip beside the center; still NO proof)
1. Sideways mega-check (`p2/megacheck.py`, `p2/megabatch.py`; outputs `p2/mega_R0_N1e6.txt`, `p2/mega_r16_N10000.txt`). For a given right half R the left half is forced, and it can be computed column by column with big integers (col(-1) = (C>>1) xor (C or Y), col(-k-1) = (col(-k)>>1) xor (col(-k) or col(-k+1)), cell at time 0 = bit 0).
   So a counterexample search costs 2^(right width), not 2^(left+right). A seed with right half R exists only if the forced left half is zero beyond some depth.
   - R empty, depth 1,000,000, both phases: last one at depth 999,999. Longest zero run 22 (phase 0, after depth 564,972) and 20 (phase 1, after 564,973; the phases are not independent). Record runs, phase 0, depth:length = 0:0 1:5 163:7 863:10 3697:12 26358:13 78324:16 193422:17 264572:19 564972:22.
   - Every right half of width <= 16 (65,536 x 2 phases), depth 10,000: smallest last-one depth 9,986. Longest zero run 27, after depth 8,300 (R = 1111100010100, phase 1). Longest run by number of digits of the depth, 1:8 2:17 3:25 4:27. The run-length histogram halves at each step (about 650 million runs). 23m27s on 3 processes.
   - Checked against the slow method (`p2/forced.py`) on 30 random right halves, against the SAT table for w = 2..12, and on the period-7 case.
   Reading: no seed with right width <= 16 and left width <= 9,986 has an alternating column forever. Zero runs behave like coin flips: the longest is about log2 of the number of places tried. This is a bound, not a proof.
2. Merging test (`p2/merge.py 6000 60`). Does the right half-plane forget R, so that column 1 becomes the same as for R empty? No. 65 right halves (widths 1 to 40), 6,000 steps: none merged. Column 1 still differed in the last 20 steps in every case, at 2,031 to 3,675 of the 6,000 steps, and the leftmost differing cell stayed within a few cells of the center.
   So the question does not reduce to the single sequence for R empty.
3. The strip beside the center (`p2/layer.py 20000`; 31 right halves, events after step 600, 64,388 gaps, all 3 or 5).
   - There is NO deep regular background on the right. Rows differ from the row 10 steps earlier already at cell 1 to 20 (mean 7.6). The 155 background is on the left only, where it is forced. My earlier picture of 3s travelling through a background on the right was wrong.
   - At every even time with column 1 = 1, cells 1..4 are 1110.
   - Cell 5 at that time decides the next gap: 1 gives gap 3, 0 gives gap 5. No exception in 64,388 gaps.
   - Number of distinct patterns of cells 1..k at those times, k = 2..25: 1 1 1 2 2 3 3 5 8 13 18 30 48 79 119 185 282 428 624 927 1372 1982 2826 4037 (of 2^(k-1) possible). Ratio about 1.45 per cell.
   - A second run with 131 right halves (281,164 gaps, including the gap-2 behaviour) gave slightly larger counts (4 at k=5, 154 at k=16, 1,144 at k=21); the first five cells still decided the next gap every time. So the counts above are not shown to be complete.
   Likely reason for the restriction (NOT proved): x_{t+1}(1) = x_t(0) xor (x_t(1) or x_t(2)), so where column 1 is 0 the cell in column 2 is forced; freedom enters from the right only where column 1 is 1, and so on outward.
   Reading: the 3/5 sequence is cell 5 sampled at certain times, and cell 5 is at the edge of the chaotic part. There is no intermediate structure (signals, collisions) to exploit. Predicting the 3s is the same kind of problem as predicting Rule 30.
Status: period 2 is NOT proved.

## 2026-11-21 (period 2, fourth entry: possible rows against visited rows; the 1.45 rate is NOT a bound)
Follow-up to item 3 of the previous entry, where I guessed the row restriction could be proved from "column 1 = 0 forces the cell in column 2".
- `p2/rowlang_sat.py T K`: exact count (one SAT call per prefix) of words w of length k, first cell 1, such that some right half at time 0 gives w in cells 1..k at even time T with column 0 = t mod 2 throughout. Counts for k = 1..14:
  T=6: 1 2 3 4 6 10 17 29 51 90 161 288 514 921
  T=12: 1 2 3 4 6 10 17 28 49 83 139 241 414 709
  T=24: 1 2 3 4 6 10 16 26 44 74 122 195 321 541
  T=48: 1 2 3 4 6 9 14 23 38 63 105 165 269 450
- `p2/rowbound.py tau K`: automaton reading the row left to right, keeping columns over the last tau steps; a necessary condition, so an upper bound. tau=6, k = 1..22: 1 2 3 4 6 10 17 29 52 92 165 290 524 933 1677 3010 5435 9861 17892 32582 59613 109322 (last ratio 1.83; 1.98, 1.93, 1.91, 1.89, 1.87 for tau = 1..5). Agrees with SAT at T=6 up to the expected excess (92/290 against 90/288).
  First version of this script had a bug (start set M-1 instead of 2^M-1) that undercounted; fixed before any number above was recorded.
- `p2/satur.py 10000 640`: visited counts at 35,239 / 147,028 / 595,053 events (gap-2 runs left out): k=5: 2 2 2; k=8: 3 3 4; k=10: 8 8 9; k=12: 18 18 21; k=14: 47 48 51; k=16: 116 119 122; k=18: 277 288 299; k=20: 604 668 709. They creep up with data.
Reading: the possible set at look-back 48 (450 at k=14) is about nine times the visited set (51), and cells 1..4 still have 4 possible patterns against 1 visited. The possible set shrinks with T, slowly.
Either it converges to the visited set at look-backs far beyond 48, or the visited rows are the typical ones and rare rows remain possible. Not decided. The 1.45 per cell is a rate of visited rows, not a proved bound. The forcing remark alone does not prove it.
  T=96 (k = 1..12, 192 s): 1 2 3 4 5 7 12 21 35 55 89 135. Still shrinking: at k=12 the counts are 288, 241, 195, 165, 135 for T = 6, 12, 24, 48, 96. T=200 was started and had not finished when this was written.

## 2026-11-21 (period 2, fifth entry: attack on "one column plus half of the next"; one elementary lemma; still NO proof)
Question: column 0 is periodic and column -1 is known at odd times only. Is that enough to run a Kopra-style argument?
1. Simple cells (`p2/cells.py 16 30 8`). Over all no-11 words e, the cells of the forced left half-plane that are constant or a single bit of e (or its negation) are exactly those in columns -1 to -6 already known (new: column -5 at odd times is not e(s+1), column -6 at even times is e(s+2)). Nothing simple from column -7 on, out to column -30. Restricting e to the 2,111 words of length 26 the right side can produce changes nothing (out to column -44). So there is no line of cells that pins e.
2. Repetition lemma (proved by hand, checked by `p2/repeat_check.py`). Let the seed's leftmost one be at -w and let e be the alternating-column sequence. For all 0 <= i < i2: if e[i..i+m) = e[i2..i2+m) then 2m < w + 2*i2.
   Proof. The cell at depth k at time 0 depends only on e(0..floor((k-1)/2)) (sideways formulas). So the left halves at times 2i and 2*i2 agree at depths 1..2m. At time 2i the left half is zero beyond depth w+2i. At time 2*i2 it has a one at depth w+2*i2 (the left edge moves one cell per step), and w+2*i2 > w+2i. If 2m >= w+2*i2 that one would have to be a zero. QED.
   Consequences: e is not eventually periodic (an elementary proof for this case, no Jen/Kopra needed); the first m - w/2 factors of length m are pairwise distinct; a block that repeats with period j starting at position i has length < i + 2j + w/2.
   Check: every seed in [-7,7] (32,767), inside its surviving window: 1,616 repeating pairs, 0 violations.
3. Strength (`p2/repeat.py 10 300`): because e starts with long period-7 repetitions (gaps 2,5,2,5,...), the lemma alone gives a lower bound on the left width for 887 of the 1,024 right halves of width <= 10: more than 100 for 247 of them, up to 532. (Right halves whose e has two ones in a row are not filtered out; they are dead anyway.) The mega-check bounds are far larger; the lemma's value is that it is a proof.
4. Why it stops. The lemma uses one known one in the later left half: the edge at depth w + 2*i2. That bound grows with i2, so it says nothing about repetitions late in the run, and late in the run e only repeats in short blocks. To finish one would need a one within a bounded distance beyond depth w+2i in the later left half, that is, a bound on zero runs inside the pattern. Zero runs there are observed to grow like the log of the depth (22 by depth 565,000) and nothing bounds them.
   So "one column plus half of the next" gives a real constraint (no early repetition) but not periodicity of the columns to the left, and I found no way to close the gap.
5. Linearity test (`p2/poly.py mode K`): left columns as polynomials over GF(2) in the bits of e. With u = e placed on even times and S the time shift, columns -1 to -6 are LINEAR in u once e has no two ones in a row: -2: Su+u; -3: S^2u+Su+1; -4: S^3u; -5: S^4u+S^2u+Su+1; -6: S^5u+S^4u+S^3u+Su. The first nonlinear term is e(s)e(s+2) in column -7.
   If the columns stayed linear under the right side's gap rules, a finite left half would force a linear recurrence on e, hence eventual periodicity, contradicting the repetition lemma. They do not: with only gaps 5 and isolated 3s allowed, the time-0 cell has degree 1 to depth 11, degree 2 by depth 13, degree 4 by depth 32 and degree 5 with 87 monomials at depth 44 (no11 alone: degree 5, 27 monomials at depth 21). Slower growth, but growth. This route is closed.
6. The repetition lemma is now machine-checked: `lean/Repeat.lean` (core only, `lake build Repeat`, axioms propext and Quot.sound, no sorry). `left_det`: two evolutions agreeing on columns 0 and -1 for n steps have starting rows that agree at depths 1..n. `left_edge_gen`: the left edge of any row moves one cell per step. `repeat_bound`: for ANY Rule 30 evolution of a row with leftmost one at -W, if columns 0 and -1 read the same for n steps from time a as from a later time b, then n < W + b. `repeat_bound_alt`: the alternating case exactly as in item 2 (2m < W + 2*i2).
   Caveat on novelty: the qualitative consequence (two adjacent columns cannot both be eventually periodic for a finite seed) is Kopra's theorem for this rule; what is added is the explicit bound and a core-only formal proof. Not checked against the literature.
7. Corollaries added to `lean/Repeat.lean` (same axioms, no sorry): `two_columns_never_periodic` (any row with a leftmost one: columns 0 and -1 are never both eventually periodic with a common period; this is Jen's / Kopra's two-adjacent-columns theorem for Rule 30, for this pair of columns), `seed0_two_columns` (the single-cell pattern), `alt_e_never_periodic` (alternating center column forever implies column -1 at even times is not eventually periodic). These formalise known results; the explicit bound in `repeat_bound` is the only part that may be new.
8. Right-side language to length 48 (`p2/rightlang_sat.py 48 0`, output `p2/counts48_ph0.txt`): 4502 5153 5875 6664 7541 8534 9649 10876 12231 13730 15384 17196 19197 21389 23809 26482 29422 32656 for n = 31..48. The growth ratio is 1.110 at n = 48 (1.157 at n = 30) and still falling. Exponential with a small base or slower is still not decided.

## 2026-11-21 (SAT horizons 57..82, run stopped at the owner's request)
CaDiCaL via `src/mint.py`, period 2, A:T = 57:68 58:69 59:69 60:70 61:74 62:74 63:76 64:76 65:76 66:81 67:81 68:81 69:81 70:83 71:83 72:83 73:84 74:85 75:86 76:87 77:89 78:89 79:90 80:93 81:93 82:97. Horizon never decreases. Gap = T - A between 10 and 15 (15 at A = 66 and 82), still below the 17 at A = 19.
A = 82 took 12,937 s. Widths 83 to 86 were running for more than three hours each when stopped; 87 to 100 never started. UNSAT answers are not certified.
The rows 57..82 are appended to the public `results/gap_period2_exact.csv` (not committed when written).

## 2026-11-22 (the Lean files re-checked by Tenet)
Tenet (github.com/keithadler/tenet, commit 985ab13, C#, built with .NET SDK 10 and run with DOTNET_ROLL_FORWARD=Major because it targets net8.0) on the public repo's compiled files, Lean 4.36.0, `tenet check <file>.olean --all`:
ConstColumn: 64,948 checked in 669 modules, 0 failed. Reduction: 64,982 in 670, 0 failed. Period2: 64,958 in 670, 0 failed. Repeat: 65,055 in 672, 0 failed. About 11 s each.
`tenet axioms`: no_const_column: propext, Classical.choice, Quot.sound. finite_never_periodic_gives_problem1, repeat_bound, repeat_bound_alt, two_columns_never_periodic, seed0_two_columns, alt_e_never_periodic: propext, Quot.sound. alt_forces_col4: propext. Same as Lean's `#print axioms` in every case.
Tenet is the owner's own kernel: a second implementation, not a second party. nanoda was not run (not installed).

## 2026-11-22 (two side experiments: XOR of the two sides; horizon by left width and right width)
1. XOR of the sides (`p2/xorsides.py 3000 1200 200`): six configurations with an alternating column (random right half of width 40 plus its forced left half), times 600..1199, k = 1..200, offsets d = -4..4: x(-k) == x(k+d) in 49.5% to 50.4% of cases at every offset. No relation in bulk.
   Exact at even times in all 1,800 samples: x(-1) != x(1), x(-2) == x(1) (both known), x(-1) == x(4), x(-2) != x(4), x(-5) == x(3) (observed, not proved; all within five cells, the strip again).
   On paper: D(k) = x(-k) xor x(k) evolves by Rule 150 plus x(k)x(k+1) + x(-k)x(-k+1), which does not cancel, so D obeys no rule of its own.
2. Horizon grid (`p2/grid.py 20 150 4`, output `p2/grid_r20_a150.txt`, 73 s). H(a, r) = max over right halves of width <= r, both phases, of the depth of the first forced one beyond a. Diagonal equals the SAT table for w = 2..12.
   Mean gap H - a for a in 50..150, r = 0..20: 2.2 3.4 3.7 4.8 5.2 6.1 6.8 7.7 8.4 9.6 10.2 10.7 11.2 11.7 12.4 12.7 12.8 13.4 13.6 13.9 14.0. Largest gap per r: 6 10 10 10 10 15 17 17 17 17 17 17 17 17 18 18 18 19 19 19 20.
   For fixed r the gap is flat in a (r = 8: 8.8, 8.2, 8.6 over three bands of a); for fixed a it saturates once r > a. So the gap is governed by the smaller width. The 17 at w = 19 needs right width 6 only.

## 2026-11-22 (two more negative tests: primes; is the right-side map a finite machine?)
1. Primes (`p2/primes.py`, 60,000 steps). Density of ones at prime positions against all positions, in standard errors: Rule 30 center column of the single cell -0.26; forced left half for the empty right half -0.13; e for the empty right half -1.01; which gaps are 3s +0.14. Residues mod 3, 5, 7: largest |z| 2.30 (e mod 5, explained by e being mostly gaps of 5; samples are not independent). No sign of any link.
2. State count (`p2/states.py nmax j`). Two right-half prefixes of length n are the same state if, for every filling of the next j cells, column 1 at even times reads the same from time n on. Distinct states for n = 7..12 with j = 6: 31 27 32 25 28 24 (flat in n). With j = 8, n = 7..13: 60 56 64 54 68 55 101. With j = 10, n = 7..11: 83 103 137 120 188. With j = 12, n = 7..9: 103 153 239 (of 128, 256, 512 prefixes).
   Reading: for a fixed look-ahead the count is roughly flat in n, but it about doubles for every two more cells of look-ahead and shows no sign of levelling off (239 of 512 at n = 9, j = 12). So the map from right half to e is not a finite-state machine; with enough look-ahead most prefixes are different states. The idea of answering "finite in, finite out" by automaton methods is closed.

## 2026-11-22 (a different representation: Rule 30 as dynamics on sets of natural numbers; exact, verified; does NOT solve period 2)
Any binary sequence f(t) is uniquely a sum over a set A of natural numbers of C(t, m) mod 2, and C(t, m) is odd exactly when m is a bitwise submask of t (Lucas). In that basis: the time difference f(t+1)+f(t) subtracts 1 from every element (dropping 0), and the pointwise product of two sequences takes m | n (bitwise OR) over all pairs, mod 2.
1. Columns (`p2/coltower.py`). With C_k the set of column -k: C_{k+1} = (C_k - 1) xor C_{k-1} xor (C_k OR-product C_{k-1}). Verified on 40 random finite seeds (N = 256, 40 columns).
   - The alternating column 0,1,0,1,... is the single set {1}; the constant column 1 is {0}; a column with period 2^j is a subset of [0, 2^j).
   - A column that is zero before time T has all elements >= T. So a seed with leftmost one at -w is finite on the left exactly when min C_k = k - w for all large k: the sets must drift upward one unit per column.
   - Derived by hand from the recurrence and then confirmed: min C_k + 1 is in C_k exactly when min C_k is odd. This is the known edge structure, obtained in one line.
   - With e's set M: C_1 = {0} xor 2M xor (2M+1), C_1 OR-product C_0 = {1}, C_2 = C_1 - 1.
2. Right diagonals (`p2/tower.py`). With A_d the set of the d-th diagonal from the right edge: A_d = [seed bit]{0} xor ((A_{d-1} xor A_{d-2} xor A_{d-1} OR-product A_{d-2}) + 1). Verified against direct simulation to d = 22. Period doubling is automatic (period = power of 2 above the largest element); min A_d = ceil(d/2) is the left edge.
   The sets look like random half-density subsets (123 of 256 at d = 20).
Reading: Rule 30 is exactly the interplay of "subtract one" (integer borrow) with bitwise OR. Period 2 becomes: starting from C_0 = {1}, can the sets C_k escape upward at speed 1? The edge (bottom of the sets) is always consistent; the obstruction, if any, is in how the bulk connects to {1}, and the bulk is as irregular here as in the cell picture. No proof. Not checked whether this representation is in the literature.
   PRIOR WORK, found by search after writing the entry above: this representation is NOT new. T. Nersissian, "Diagonal Periods and Newton Supports of Rules 30, 86 and 135", arXiv:2609.25077 (2026), encodes a binary sequence by the indices of its odd binomial coefficients ("Newton supports"), with Lucas' theorem, OR-convolution for products and increment for the shift, and applies it to the diagonals of Rule 30 (period lower bound floor(m/2)+1 at depth m, a Fibonacci ceiling, infinitely many period doublings). A companion paper is arXiv:2609.25078. I read the abstract and searched the HTML text; I did not read the paper through.
   That paper states that its fixed-diagonal theorems do not determine the behaviour of the center column. I did not find the column version (item 1 above: columns as sets, a finite seed as "the minimum rises by one per column", the alternating column as {1}) in the text I searched, but it is the same calculus applied sideways and may well be there or elsewhere. Treat item 2 as a re-derivation of known work and item 1 as unverified for novelty.

## 2026-11-22 (another representation: gates; exact, verified, equivalent; does NOT solve period 2)
`p2/gates.py`. Rule 30 is x_{t+1}(i) = not x_t(i-1), except where x_t(i) = x_t(i+1) = 0 (a "gate"), where it is x_t(i-1). With z = x xor (t mod 2), bits slide right unchanged along diagonals and flip exactly at gates; the alternating column becomes a column of zeros, and z evolves by Rule 225 on even steps and Rule 120 on odd steps.
- Each cell = the starting cell on its diagonal, flipped once per non-gate step. For a row that is zero beyond -w, the center column at time k is (k - number of gates met by the k-th diagonal) mod 2 for k > w; so the column is 0,1,0,1,... exactly when every incoming diagonal meets an even number of gates. Each gate is met by exactly one diagonal.
- Parity of ones in row t+1 = parity of the number of blocks of ones in row t (finite rows). Half-line versions: S_L(t+1) = (a or c)(t) + blocks_L(t), S_R(t+1) = c(t) + y(t) + blocks_R(t), mod 2.
All four checks pass (30 random seeds; one forced configuration, 299 diagonals). The parity of block counts does not close: its own update needs counts of longer patterns, and so on. So this is a restatement, not a reduction. Not checked against the literature (Brunnbauer's diagonal sums are close).

## 2026-11-22 (five independent agents attacked period 2, each claim checked by a separate referee agent; NO proof; first proved results about the right side)
Run as a workflow: five attackers (Kopra's paper; combinatorics on words; invariant search; record seeds; blank slate), then a referee per attacker told to refute. Full reports and all their code are in `p2/agents-2026-11-22/` (`result.json` has every statement and verdict). None claimed a proof. What survived refereeing, and what I re-checked myself:
1. TRAPS AND WALLS ON THE RIGHT (found independently by three agents; finite closure computations; reproduced by referees with their own code).
   - Main trap: an explicit set of 1,518 pairs (boundary value, cells 1..16) that is closed under the rule for BOTH values of cell 17 (`agents-2026-11-22/survivors/cert_T35.txt`). Once a right half's first 16 cells are in it, then forever, whatever lies further right: at every even time with column 1 = 1, cells 1..4 are 1110, and the gaps of e are only 3 and 5. I re-checked this with my own code: closed, 173 event states all 1110, gaps exactly {3, 5}. A second agent found the same thing at window 18 (4,214 states) with e in the factor language of {5, 3555, 353555, 35353555}^omega (38-state automaton, growth 1.092).
   - Walls: explicit finite words in the first 19 to 34 cells that force e to be exactly periodic forever whatever lies further right (gap 2 in two forms; gaps 2,5). With `alt_e_never_periodic` (Repeat.lean) this EXCLUDES every finite seed whose right half ever shows one, for every left width. I spot-checked one (cells 1..20 = 00000101000001011100: e = 0101... in 3,000 random continuations).
   - Census (measured, reproduced): all 262,144 right halves of width <= 17, both phases, enter the main trap or a wall within 3,355 steps; 9,367 enter a wall and are excluded outright. Not proved for all right halves, and false for adversarial infinite ones.
   - CORRECTION to PERIOD2_NOTES.md: "at least three 5s between two 3s" is false; 3,5,3 occurs (first at position 1580 for the empty right half).
2. Ceiling on the right-side language: an automaton of necessary conditions (cells 1..k, cells k+1, k+2 free) gives growth at most 1.0961 per symbol at k = 24 (computer-assisted, reproduced by the referee).
3. Left side simplified: under alternation the left half-plane is exactly Rule 30 on a half-line with the boundary cell held at 0 (at odd times column -1 is 1, so the boundary's value does not matter). Trivial once seen.
4. Kopra's framework cannot prove period 2 on its own: the agent built a rule in his class (two layers of Rule 150 that swap) with a finite seed whose column has exact period 2. So any proof must use Rule 30's OR. Also: for Rule 90 a finite seed has an eventually periodic column iff it is mirror-symmetric (proved by hand by the agent, not formalised).
5. No additive conserved quantity or linear recurrence of local counts exists for Rule 30 at the sizes searched (windows up to 8, 3 steps, mod 2, 3, 5, with and without a position twist). Column -7 at even times is 1 + e(s+2) + e(s+3).
6. One-sided survivors (left half only, e unrestricted): none for left width <= 50; behaves like coin flips.
Refuted or overreaching (per referees): part of the Kopra agent's statement 4 (a "leftmost difference moves right" step, false for Rule 30); the invariant agent's inference from finite depths to all depths; the blank-slate agent's claim that no trap exists for the sideways map.
Where it stands: a counterexample's right half must avoid every wall; if the census holds in general it must enter the main trap, where e is a sequence of 3s and 5s from an explicit automaton. Nothing shows a finite left half cannot match such a sequence. That is the same wall, now with the right side pinned down exactly.

## 2026-11-22 (attempt to prove "every finite right half enters the main trap or a wall": NOT proved; the finite-window route is closed)
Code in `p2/avoid/` (`avoid.py`, `beat.py`, `lang.py`, `gaps.py`, `lam.py`, `sample.py`). Idea tried: if staying outside the main trap T35 forever forced columns k and k+1 (or just column 1) to be eventually periodic, the two-columns theorem / `alt_e_never_periodic` would finish it for any counterexample. It does not.
1. States (boundary value, cells 1..k) from which some choice of cell k+1 at every step stays outside T35 forever (greatest fixed point): k = 16: 87,722 of 131,072; k = 18: 303,698 of 524,288; k = 20: 1,039,304 of 2,097,152.
2. Recurrent parts of that graph. Small ones have column 1 forced periodic (walls: e.g. the 188-state closed component at k = 20 with column 1 = 1100 repeating, period 8 in time, no exits). But there is one large strongly connected component (5,130 states at k = 16; 11,291 at k = 18; 23,184 at k = 20; it doubles every two cells) in which column 1 is NOT forced: at e = 1 events the gaps 2, 3, 4 and 5 all occur, and the number of column-1 words of length n grows exponentially (1,604 at n = 60 for k = 16; 1,128 for k = 20; about 1.065 per step at k = 20, falling slowly with k).
   So an adversary choosing the far cells can stay out of the trap forever with a non-periodic e. Whether a finite right half can do so depends on what column k+1 actually does, i.e. on a single interior column of Rule 30 avoiding a pattern forever. No known theorem controls that; it is a question of the same kind as the original problem. No finite window can settle it.
3. Coin-flip model: with cell 17 replaced by fair coin flips, the chance of still being outside T35 falls by a factor 0.9980 per step (half-life 347 steps). That fits the long entry times seen in the census (latest 3,355).
4. Wider right halves, random samples (`sample.py`): width 40 (3,000 samples), width 100 (2,000), width 300 (500): every one entered T35 or a wall within 2,540 steps (T35 5,302; walls 198). Median entry time about 30 steps, 99th percentile about 1,000. Measured, not proved.
Standing: "every finite right half enters the trap or a wall" is true in every case tried (exhaustive to width 17, 5,500 random wider ones) and is not provable by closure computations.

## 2026-11-22 (a counting law for the gap: it fits; heuristic, NOT a proof)
`p2/gaplaw.py`, `p2/gaplaw2.py`, `p2/rightlang_w.py` (outputs in `p2/gaplaw_out/`).
Model. A seed of width w is fixed on the left by the first ~w/2 values of e (left-permutivity). After time w each further step is one yes/no coincidence (odd time: column -1 must be 1; even time: it must be NOT e). If these behave like fair coin flips, the expected number of candidates alive at time T is N_w(T/2) * 2^-(T-w), N_w(n) = number of words e of length n that right halves of width <= w can produce (both phases added). Predicted horizon: first T where that is below 1. No fitted parameter.
Exact N_w by SAT (both phases): w = 30 (n to 22): 1054 + 976; w = 38 (n to 26): 2111 + 1947; w = 46 (n to 30): 3908 + 3578; w = 54 (n to 34): 6664 + 6054. The phase-0 counts equal the unrestricted counts in `counts48_ph0.txt` at every length, so the width limit removes no word at these sizes.
Predicted gap / measured gap: w = 30: 11 / 9; 38: 12 / 10; 46: 13 / 11; 54: 14 / 12. Off by exactly 2 each time, same slope.
Cruder version over all widths (unrestricted phase-0 count doubled): for w = 29..82 predicted minus measured is between 0 and 5, mean 3.1. The gap 17 at w = 19 is an outlier the law does not explain (predicted 9).
Reading: the gap is about log2(number of words the right side can make) minus 2. It is small because the right side can make few words (about 1.10 per symbol, not 2), not because of anything logarithmic. If the word count keeps growing exponentially the gap grows LINEARLY, by about 0.07 per unit of width: about 16 at w = 100, 24 at w = 200, 90 at w = 1000 (upper guesses; the growth ratio is still falling). This replaces the "C log2 w" guess in the public README, which the data never distinguished.
It is consistent with no counterexample (a survivor would need infinitely many coincidences) but proves nothing: "the coincidences behave like coin flips" is exactly the unproved part.

## 2026-11-22 (walls proved in Lean: an infinite family of seeds excluded for all time)
Public repo `lean/Wall.lean` + `lean/WallData.lean` (copied to `lean/` here), generator `src/p2/mkwalls.py`, certificates `results/p2/walls/cert_T2*.txt`, `cert_T25.txt` (the agents' files, unchanged).
- `wstep k c s f`: one Rule 30 step of cells 1..k as a natural number. `win_step`: it agrees with `evo` (proved from the `Nat.testBit` lemmas, no computation).
- `wall_excluded`: for a list T of (phase, center value, strip) with `Closed` (closed under `wstep` for both values of cell k+1, phase +1 mod m) and `Labeled` (cell 1 = bit `phase` of a word w): a row with a leftmost one and an alternating center column never has (center, cells 1..k) in T. Proof: invariant by induction, so column 1 has period 2m from then on, so column -1 at even times is periodic, contradiction with `alt_e_never_periodic`.
- Four instances with `Closed` and `Labeled` by `decide`: T2 (k = 19, 109 states, m = 8), T2b (k = 26), T2c (k = 33), T25 (k = 31, 225 states, m = 14). `wallT2_example`: cells 1..19 = 1001100101011000000 (bits of 6809) excludes the row.
- No sorry. Axioms: propext, Classical.choice, Quot.sound (Classical.choice is new relative to Repeat.lean; it comes in through simp/decide lemmas, not looked into). Build 6 s.
- Tenet on Wall.olean --all: 65,117 checked in 674 modules, 0 failed; same three axioms for `wallT2_example`.
The main trap T35 is not formalised (it excludes nothing by itself). Public README, PERIOD2_NOTES.md (new subsection in section 4) and OPEN_QUESTIONS.md updated; nothing committed in either repo.

## 2026-11-22 (the main trap proved in Lean)
Public repo `lean/Trap.lean` + `lean/TrapData.lean` (copied to `lean/` here), generator `src/p2/mktrap.py`, certificate `results/p2/walls/cert_T35.txt`.
- Data: the 1,518 states labelled by age = steps since the last event (center 0 and cell 1 = 1): 1,570 labelled states (52 states carry two ages), in ten buckets by age; the center value is the parity of the age.
- `TClosed` (closed under `wstep` for both values of cell 17; age updated correctly; an event only after age 5 or 9; age never passes 9) and `TLabeled` (at an event: age 0 and cells 2,3,4 = 1,1,0), both by `decide +kernel`.
- `trap_forever`, `trap_cells` (cells 1..4 = 1110 at every event), `trap_gap` (next event exactly 6 or exactly 10 steps later, none between). Hypothesis: alternating center column only.
- No sorry; axioms propext, Classical.choice, Quot.sound. Build 9 s. Tenet on Trap.olean --all: 65,146 checked in 676 modules, 0 failed.
- First attempt with one flat list of 1,570 triples and list membership did not finish in 10 minutes; bucketing by age fixed it.
Period 2 now stands as two unproved statements: (a) every finite right half ends in the trap or a wall; (b) no finite left half matches a 3/5 sequence the trap allows.

## 2026-12-27 (Lean proof of spacing inside T35)

Under the alternating center hypothesis, at any event t in T35, cell 5
at t equals the event bit at t+6. There is no event at t+12.
Thus a gap of 3 in e forces a gap of 5 immediately afterwards.
This allows 3,5,3. It does not settle trap entry or left-half compatibility.

In lean/TrapSpacing.lean, predict_correct proves that after n steps the
first 16-n bits are determined by the event window and alternating center.
check_states checks all 173 age-zero windows by kernel reduction.
short_then_long uses trap_gap at t+6 to locate the next event at t+16
and exclude every intermediate time. This formalizes a restriction
already implicit in the earlier computational language analysis.

Run `cd lean && lake build TrapSpacing`. Both spacing and short_then_long
report only propext, Classical.choice and Quot.sound.

## 2026-12-27 (finite left half at T35 entry)

Assume the center alternates starting at zero. At any T35 event, Lean
proves that the row has a one in each of the depth intervals [94,100]
and [120,130]. At ANY time in T35 it has a one in [110,140].
Thus if the initial left half is zero past W, trap entry at time t
requires W+t >= 110. Late entry remains possible.

The gap 3 must be paired with the next 5. In physical time the resulting
blocks have length 10 or 16, with events at offsets {0} or {0,6}.
Column -1 is the complement of the event bit. Its packed blocks are
1022 and 65470, low bit first. With columns r,c ordered right to left,
the next column is (c >> 1) XOR (c OR r). Initially r can be replaced by
zero since c is one whenever the center is one. Each step loses one
known time bit. The first n bits therefore recover depths 1 through n.

Lean checks that every path covering n times has a one beyond depth w
for (n,w) = (100,93), (130,119). The final block may extend beyond n.
From any trap state an event follows within 10 steps. A one at depth
120..130 then has an ancestor at depth 110..140 at the original time.
Build with `cd lean && lake build TrapEntry`. The theorems depth100,
depth130, entry and exclude_of_unbounded use propext, Classical.choice
and Quot.sound. The last theorem is conditional. It would suffice to
prove that for every w some n passes the check. That uniform statement
is OPEN and could be stronger than necessary, as the block list permits
paths which the right side might never realize.

Independent Python check: run `python3 p2/left_trap.py` at repo root.
Every reconstructed prefix was also run forward with alternating center.
Counts include distinct paths that agree up to the horizon. Min is the
minimum deepest one over these truncated reconstructions.

| n | paths | min |
|---|------:|----:|
| 100 | 330 | 94 |
| 130 | 1609 | 120 |
| 160 | 8117 | 144 |
| 180 | 24344 | 168 |
| 200 | 73217 | 187 |

Only the first two rows have corresponding Lean lower bounds.

## 2026-12-27 (official B35 mass divergence)

See [mass/README.md](mass/README.md). Checked against the unchanged
WolframInstitute/Rule30PrizeKit d21a0ec. Exact thresholds 72 and 100
for budgets 25 and 36 respectively. Proved mass_iff_exits, raise_by_count
and mass_iff_any_min in Lean. The last criterion incorporates the
Formalize chat's suggestion to allow any tied minimum. Its unbounded
hypothesis remains open. No submission made.

## 2026-12-27 (simultaneous B35 failures and density of low-mass returns)

[Rescue and Density](mass/README.md#counting-simultaneous-failures) passed
the official-kit check. Exactly 37 simultaneous failures through horizon
100. At every odd horizon some seed within one live cell of the minimum
fails next. Uniform geometric upper bound on the fraction of low-mass
later rows using the Formalize chat's spacing idea. The missing result is
an unbounded supply of failures at the exact minimum initial mass.

## 2026-12-27 (the six-step deletion test)

The [mass notes](mass/README.md#when-deleting-the-extra-cell-works)
give the exact high-bit deletion criterion and its limitation. At h=105
the extra cell is necessary. At 107 deletion yields a true minimum
failure. Formalize's threshold checks at 120 and 123 were incorporated
and rebuilt locally. The independent enumeration through H=200 found
137 transitions with a minimum failure, 67 simultaneous. The unbounded
claim remains open.
