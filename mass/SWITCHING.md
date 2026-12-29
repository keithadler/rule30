# How often can the gaps switch?

[Adjacent zeros at bits 8 and 9](WHITE.md) gives a sharp 54-tick deadline for 1,048,576 seeds and an exponentially decreasing bound on the fraction of avoiding prefixes. Mass divergence remains open.

In the one-sided B35 model, a finite nonzero reset seed cannot pass the
[448-entry test](INTERIOR.md) forever if the gaps switch at every adjacent
pair except for logarithmically many repeats, in the precise sense below.
The repeats can occur anywhere. **Mass divergence remains open.**

## Counting repeats

In the first n+1 gaps let e count adjacent equal pairs, either (6,6) or
(10,10). Write L for the integer base-two logarithm of the seed and
P(t) = max(2(L+64), L+64+t). Set A = P(0).

[frequency](AltFrequency.lean) proves that if

    2^e ≤ 2n     and     n > 24 · 2^(12A) · A,

then some test at index 0 through n fails. The same file proves `window` for any later reset t.
Count repeats from t, replace A by P(t), and the failing index from the
original seed is at most floor(t/10)+n+1. The cutoff is very large. For individual examples [tableFailure](AltTable.lean) gives a
more useful comparison. If the first n+1 tests pass and the gaps end at
tick b, then

    357^(e+1) P(b) ≤ 650^(e+1) P(0).

Each repeat starts another alternating segment. The proof
[pulls an alternating pattern backwards](AltLap.lean) by 32 ticks.
One end advances 325 columns while the other advances 32. This costs
293 columns of agreement and moves the far end 357 columns relative to
the seed edge. [Partial steps](AltSlope.lean) control the rounding.
The [segment estimate](AltWindow.lean) multiplies P by at most 650/357,
and [necessary](AltGaps.lean) composes it from any reset.

## Two ways to force arbitrarily late misses

The attempted orbit keeps advancing even after a failed check. A miss
on that orbit does not imply that the original seed survived until then.

* [arbitrarilyLate](AltSparse.lean) uses the departure index k at each
  jump. A passing jump with k=12 represents one six followed by one ten.
  Fix any positive integer B. Charge zero for k=12 and otherwise charge
  the ceiling of (k+4)/B. If the cumulative [charge](AltCharge.lean) m
  through n jumps satisfies 2^m ≤ n for arbitrarily large n, then there
  are arbitrarily late misses. For example, this allows exceptional jumps
  of bounded duration at one-based indices 2, 4, 8, 16 and so on.
* [unbounded](AltMixed.lean) allows clusters of exceptions. After any
  finite prefix, prescribe successive runs of 1, 2, 4, 8, … jumps with
  k=12, separated by arbitrary finite lists of gap digits. Let D(j) be
  the total intervening duration before run j, starting at j=0. If
  1024 · 2^j − 293 D(j) is unbounded above, then misses occur inside
  arbitrarily late prescribed runs. This includes D(j) ≤ 3.4 · 2^j
  infinitely often. See also the [all-ten runs](FREQUENT-TENS.md).

## A constraint on the remaining histories

For each time m, read bit j of the row at time m−j along a diagonal.
Count newly live positions relative to the previous diagonal, then
subtract twice the number of adjacent live pairs on the next diagonal.
Sum this difference over a time interval.

[DiagonalLedger](DiagonalLedger.lean) gives the exact balance law.
[AltDiagonal](AltDiagonal.lean) distinguishes repeats of six from repeats
of ten. [AltFlux](AltFlux.lean) turns three consecutive violations of the
resulting bound into a failed table test.

[DeepFlux](DeepFlux.lean) removes columns 0 through 8. For a ≥ 12 and
a > L+1, survival through a+n+3 forces some i among n, n+1, n+2 with

    5 net(a,i) ≥ 2n − 3(L+a) − 25.

Here [deep](DeepRate.lean) counts i steps starting at a and columns
9 up to but excluding floor((L+a+n+6)/2). This gives a necessary rate
of 2/5 along those endpoints for fixed seed and start. [fromDeficit](DeepMass.lean) proves that finding one such interval
where all three endpoints fall short for each nonzero reset seed would
imply mass divergence. We have no incompatible upper bound for general mixed histories. For example, a
positive density of repeats can evade the frequency cutoff.

## Prior work and collaboration

* Troy Lowry with OpenAI Codex proved the [periodic 3,5 Gate result](https://github.com/WolframInstitute/Rule30PrizeKit/blob/d21a0ec7e678d5018ce13e6acfb89831801dac7b/lean/README.md#L654).
  [AltFilm](AltFilm.lean) imports that proof and uses its 325-column
  pattern for the 6,10 clock. The periodic pattern is prior work.
* Mateo Molina with Gemini contributed [Rule30AntidiagonalGray](https://github.com/WolframInstitute/Rule30PrizeKit/blob/d21a0ec7e678d5018ce13e6acfb89831801dac7b/lean/README.md#L1038).
  The diagonal count follows that orientation. The eight-column step uses
  [Rule30SpacingRenormalization](https://github.com/WolframInstitute/Rule30PrizeKit/blob/d21a0ec7e678d5018ce13e6acfb89831801dac7b/lean/README.md#L530)
  by Lowry with Codex, following [morpholib Theorem 14](https://github.com/fractastical/morpholib/blob/main/docs/RULE30_PRIZE_SUBMISSION.md).
* The parallel Formalize session supplied DiagonalLedger, DiagonalExcess,
  DeepFlux, DeepRate and DeepMass. The switching estimates and their application
  to the diagonal count are in the Alt modules.

## A smaller sufficient target

[viaTen](DeepReset.lean) proves that mass divergence follows if every
finite X satisfying both conditions below has bits 8 and 9 simultaneously
zero at some positive time under F. Bit numbering starts at zero.

    X mod 65536 = 33110
    X mod 2^47 ≥ 2^20

This universal statement remains open. The proof shifts an immortal
reset seed to the start of a ten-step gap. Its first 16 observations
are block10 followed by block6. The PrizeKit trace bijection fixes the
low 16 bits, retaining one of the 1,024 possible extensions of the
previous six-bit condition. This counts residues, not surviving seeds.

Formalize supplied the seven modules from DeepChain through DeepTarget.
[afterJump](DeepTarget.lean) turns a positive-time zero pair into a
failed test. [DeepBlock](DeepBlock.lean) checks all 16,384 seeds below
2^20 congruent to 22 modulo 64. Each hits within 25 observations
starting at max(12, L+2) − 8. Seeds 7382 and 321110 require the full
window under this convention. [DeepCut](DeepCut.lean) excludes any
reset seed with bits 20 through 46 all zero within five attempted
jumps, independently of higher bits.

See also Mateo Molina with Claude on [Rule30ZeroBoundaryWallCuts](https://github.com/WolframInstitute/Rule30PrizeKit/blob/d21a0ec7e678d5018ce13e6acfb89831801dac7b/lean/README.md#L531)
and the eight-column reconstruction credited above.
