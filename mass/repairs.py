"""Audit the parity filter on all accepted seeds of a given exact width."""
import sys
from frontier import accepts


def seeds(h):
    # Generate each trace once, reconstruct its row by running prefix XOR.
    def visit(t, last, a, b, x):
        if t == h:
            if x.bit_length() == h:
                yield x
            return
        d = a | (b << 1)
        shift = 1
        while shift < t:
            d ^= d << shift
            shift *= 2
        mask = (2 << t) - 1
        d = (d << 1) & mask
        if t == 0 or t-last in (6, 10):
            yield from visit(t+1, t, d, a, x | (d & (1 << t)))
        if t and t-last < 10:
            e = d ^ mask
            yield from visit(t+1, last, e, a, x | (e & (1 << t)))
    yield from visit(0, 0, 0, 0, 0)


def death(x, limit):
    last = 0
    rows = []
    for t in range(limit):
        rows.append(x)
        if (x & 1 and (not t or t-last >= 10)) or (
                not x & 1 and t and t-last not in (6, 10)):
            return t, rows + [(x >> 1) ^ (x | (x << 1))]
        if not x & 1:
            last = t
        x = (x >> 1) ^ (x | (x << 1))
    raise RuntimeError(f"no rejection through {limit} observations")


def audit(h):
    count = slots = forks = kept = empty = early = 0
    best = (-1,)
    switches = []
    for x in seeds(h):
        count += 1
        d, rows = death(x, h+128)
        assert d >= h
        any_kept = False
        for k in range(h, d+1):
            slots += 1
            z = x + (1 << k)
            free = k == d or not rows[k-6] & 1
            forks += free
            p = sum((~rows[t] >> (k-1-t)) & 1 for t in range(k)) % 2
            eligible = free and (k % 2 or p == rows[k+1] & 1)
            assert free == accepts(z, k+1)
            assert eligible == accepts(z, k+2-k%2)
            if eligible:
                kept += 1
                any_kept = True
                b, _ = death(z, d+128)
                if k == h and x >> (h-2) == 2 and x % 65536 == 33110:
                    switches.append((b, x, d))
                early += k < d and b > d
                best = max(best, (b-d, x, d, k, b))
        empty += not any_kept
    print("width parents positions pass_first eligible empty earlier_outlasting")
    print(h, count, slots, forks, kept, empty, early)
    print("max_delay parent first_failure repair_position repaired_failure")
    print(*best)
    print("switch_parents latest_repaired_failure parent original_failure")
    print(len(switches), *max(switches, default=()))


if __name__ == "__main__":
    h = int(sys.argv[1]) if len(sys.argv) > 1 else 123
    if h < 6 or not __debug__:
        raise SystemExit("Use width >= 6 and enable assertions.")
    audit(h)
