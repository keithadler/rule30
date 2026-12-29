# When the six-step pattern reaches the header

[Interior departures](INTERIOR.md) gives an exact 448-entry test and a failure bound for sparse mixed histories. Staying below the header eventually holds even without survival. Mass divergence remains open.

The question is whether the deterministic walk must terminate for every finite reset seed. That remains open.

## Variables

At a reset, write X for the current row and q for the number of low bits beneath a settled 5,500-bit header. In the two-header test starting with r + 50 free bits, a reset at time t has q = r + 50 + t. A jump uses the first index k at which X differs from the repeated 84-bit spatial pattern. The tick count for that jump is k + 4. The header phases are the 16 entries of MarkerBand.band.

## What triggers failure

For q ≥ 84, if the first q observations follow the six-step clock, the row cannot survive q + 20 observations. This is equivalent to matching the spatial pattern throughout the low q bits. The 20 is sharp for the full 16-phase test. The examples for sharpness are reset rows with a permitted header. They need not be reachable from the restricted 102-bit initial prefix.

Two consecutive successful GapOrbit signature tests require at least k + 20 observations. Thus k ≥ q rules out two consecutive passes. The earlier Spatial.walk checks fewer observations at each jump. For that walk, touching the header at the nth reset implies failure by call n + 3.

The proof covers arbitrary earlier gaps. It leaves open paths on which the first mismatch always occurs below the header and all subsequent gap checks succeed.

## How the certificate works

HeaderCycles specializes the repo's gen_wave_cases.py to every pair of header phase and free length modulo 84. For each combination the proof exhibits a finite cycle modulo a power of two whose states all fail by the deadline. WaveReturn.strip links that finite check to an arbitrary number of preceding 84-bit blocks. EdgeStart uses the return theorem modulo 2^95 to certify a witness by advancing 12 steps from a residue. EdgeWitness lifts it to arbitrarily large widths.

HeaderBarrier proves the reset and chain bounds. HeaderTrigger defines the early rejection test and proves the mass equivalence given the cycle certificate. HeaderPair applies the test to the signature orbit of a general finite seed. HeaderEnd supplies the certificate to these results and audits the resulting theorems.

## Build

Use Lean 4.35.0 with the Rule30PrizeKit and mass modules from the rule30 research branch, including HeaderStop, GapOrbit and WaveCycle. Place the source files alongside those modules. With their compiled modules on LEAN_PATH, compile in this order.

```sh
for m in HeaderCycles HeaderBarrier HeaderTrigger HeaderPair EdgeStart EdgeWitness HeaderEnd
do
  lake env lean -j 4 -M 1800 -o "$m.olean" "$m.lean" || exit 1
done
```

The Python generator is optional. The checked-in certificate is Lean source. It is the slow part of the build.
