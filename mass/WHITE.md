# How many seeds can avoid two adjacent zeros?

In the one-sided B35 model, **every seed below 2^36 congruent to 33110
modulo 65536 reaches simultaneous zeros at bits 8 and 9 by tick 54**.
That covers 1,048,576 seeds. The first positive hit for 64,904,724,822
is exactly at tick 54. Bit numbering starts at zero.

The [previous reduction](SWITCHING.md#a-smaller-sufficient-target)
shows why this one residue matters. Any immortal reset seed would
produce another immortal seed in this residue. A positive-time zero
pair contradicts survival. The universal zero-pair claim and mass
divergence both remain open.

## An infinite family

At tick t, the two bits depend only on the low t+10 bits of the seed.
[WhiteTree](WhiteTree.lean) proves this from PrizeKit's
`iter_F_mod_pow2`. It also proves that a verified early hit permits
discarding all extensions of the corresponding prefix.
[WhiteBound](WhiteBound.lean) splits the finite calculation into
kernel-checked branches. [WhiteLimit](WhiteLimit.lean) proves sharpness
and extends the same 54-tick deadline to **every** seed in the residue
with bits 36 through 63 all zero. All bits above 63 are arbitrary.

## A bound at every width

Fix the low 16 bits. Among the 2^n possible extensions by n bits, the
number that can avoid a positive hit through tick n+6 is at most

    397 · (733/500)^n.

Equivalently, the fraction is at most 397 · (733/1000)^n. In particular
it is at most 2^(−k) whenever n ≥ 3(k+9). The bound concerns an
increasing sequence of finite sets. Even a vanishing fraction could
contain a fixed exceptional seed at every sufficiently large width.

* [WhiteScore](WhiteScore.lean) assigns positive integer weights to the
  512 low-nine-bit rows. Revealing the next seed bit gives two rows
  with opposite bit 9 by PrizeKit's
  `inward_distinction_wavefront_and_first_trace_diff`. Drop each child
  with a zero pair. The sum of the weights after one step is at most
  733/500 times the original weight, checked for all 512 states.
* [WhiteCover](WhiteCover.lean) proves that the list includes every
  avoiding prefix and bounds its length by induction. At tick 7 the
  low nine bits have value 381 and weight 397.
* [WhiteRare](WhiteRare.lean) gives the stated rate and proves that an
  immortal seed must itself occur in every sufficiently long list.
  The sufficient condition `viaRare` asks for a later zero pair for each
  remaining candidate at arbitrarily large widths.

## Exact connection to the 448-entry test

[frontier_iff](WhiteFrontier.lean) proves that mass divergence is
equivalent to the following finite checks succeeding at arbitrarily
large n. Start with the list above. Keep the stated residue, require
at least one live bit in each of 20–46, 32–58 and 36–63, and apply the
first n partner checks. In the seed shifted right by eight, a zero
observation at t+4 requires exactly one zero at t and t+8.
There must be a common finite H for which each retained seed fails
a table check at some index below H. The deadline may depend on n.
This equivalence does not prove the checks succeed at unbounded widths.

The parallel Formalize session supplied ResetDecode, ResetPartner,
PartnerFast, PartnerLift, PartnerBlocks, PartnerTarget, PartnerWindow
and WhiteDynamics. Its [six-check bound](PartnerWindow.lean) excludes
the residue with bits 32–58 all zero. [WhiteDynamics](WhiteDynamics.lean)
shows that a temporal 010 at bit 9 forces a horizontal zero pair within
those three ticks. The partner test uses the eight-column reconstruction
credited in [the prior-work notes](SWITCHING.md#prior-work-and-collaboration).
The local propagation and bit-flip lemmas come from the pinned
[Rule30ZeroCoastBridge](https://github.com/WolframInstitute/Rule30PrizeKit/blob/d21a0ec7e678d5018ce13e6acfb89831801dac7b/lean/Ruliology/CellularAutomata/Rule30ZeroCoastBridge.lean).

Run `python3 verify_white.py` for an independent numerical check of the
weights and deadline. It finds 3,808 prefixes still avoiding the pair
at tick 26. The Lean proofs in [check.sh](check.sh) do not rely on Python.
