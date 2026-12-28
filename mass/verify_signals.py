"""Verify every reported witness, then audit small horizons by forward evolution."""
import csv
import sys
from frontier import accepts


def verify(path, cutoff=110):
    seeds = {0}
    minima = {0}
    with open(path, newline='') as source:
        for h, row in enumerate(csv.DictReader(source), 1):
            y = int(row["witness_hex"], 16)
            assert int(row["H"]) == h
            assert y < 1 << h and accepts(y, h)
            assert y.bit_count() == int(row["minimum"])
            if h <= cutoff:
                # Expand the actual initial-row bits rather than the B35 gates.
                seeds = {z for x in seeds for z in (x, x + (1 << (h-1))) if accepts(z, h)}
                assert len(seeds) == int(row["paths"])
                assert len(minima - seeds) == int(row["previous_minima_failing"])
                mass = min(x.bit_count() for x in seeds)
                minima = {x for x in seeds if x.bit_count() == mass}
                assert y in minima and len(minima) == int(row["ties"])
    print(f"Verified every witness through {h} and all counts through {min(h,cutoff)}.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so checks are active.")
    verify(sys.argv[1])
