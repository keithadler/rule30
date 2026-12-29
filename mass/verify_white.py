"""Independent check of the packed weights and the 36-bit deadline."""
from pathlib import Path
import re


def step(x):
    return (x >> 1) ^ (x | (x << 1))


def first(x, end):
    for tick in range(1, end + 1):
        x = step(x)
        if x & 768 == 0:
            return tick
    return end + 1


def weights():
    w = [1] * 512
    for _ in range(2000):
        new = []
        for s in range(512):
            total = sum(w[step(x) % 512] for x in (s, s+512) if x & 768)
            new.append(max(1, (500*total + 732) // 733))
        if new == w:
            return w
        w = new
    raise RuntimeError("Weight iteration did not stabilize")


if __name__ == "__main__":
    w = weights()
    source = Path(__file__).with_name("WhiteScore.lean").read_text()
    packed = int(re.search(r"\(\((\d+) : Nat\)", source)[1])
    assert packed == sum(value << (10*i) for i, value in enumerate(w))
    assert max(w) == 531 and w[381] == 397
    rows = [33110]
    for width in range(16, 36):
        rows = [x for x in rows if first(x, width-10) > width-10]
        rows += [x + (1 << width) for x in rows]
    rows = [x for x in rows if first(x, 26) > 26]
    assert len(rows) == 3808
    assert max(first(x, 54) for x in rows) == 54
    assert first(64904724822, 54) == 54
    print("512 weights verified, 3808 prefixes left at tick 26, sharp deadline 54")
