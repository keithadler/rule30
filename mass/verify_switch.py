"""Forward-evolve seeds independently of the packed diagonal traversal."""
import csv
import sys
from repairs import death
from frontier import accepts


def verify(path, cutoff=123, width=38):
    assert width in (16, 38)
    tail = 0x301c9f8156 % 2**width
    active = [tail]
    assert accepts(tail, width)
    total = latest = 0
    with open(path, newline="") as source:
        for k, row in enumerate(csv.DictReader(source), width):
            assert k == int(row["k"])
            count = int(row["candidates"])
            bound = int(row["first_empty_horizon"] or 0)
            total += count
            latest = max(latest, bound)
            if count:
                z = int(row["repaired_witness_hex"], 16)
                assert z >> (k-2) == 6 and z % 2**width == tail
                assert death(z - 2**k, 320)[0] == k
                assert death(z, 320)[0]+1 == bound > k+1
            else:
                assert not bound and not row["repaired_witness_hex"]
            if k <= cutoff:
                nxt, hits = [], []
                for x in active:
                    low = accepts(x, k+1)
                    if low:
                        nxt.append(x)
                    high = x + 2**k
                    if accepts(high, k+1):
                        nxt.append(high)
                        if not low and x >> (k-2) == 2:
                            hits.append(death(high, 320)[0]+1)
                assert count == len(hits) and bound == max(hits, default=0)
                active = nxt
    print(f"{total} candidates, latest rejection horizon {latest}")
    print(f"All counts through k={min(k, cutoff)}, every witness through k={k}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    verify(sys.argv[1], width=int(sys.argv[2]) if len(sys.argv)>2 else 38)
