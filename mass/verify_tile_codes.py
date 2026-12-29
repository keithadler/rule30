"""Generate the 448 entries and compare two periods with direct Rule 30."""
from collections import Counter

WAVE = 9033412154058778556068118
BASE = (0x237, 0xDB, 0x72, 0x06, 0x177, 0x2D8, 0x2FB, 0x312,
        0x298, 0x387, 0x1B1, 0x29C, 0x1A3, 0x35C)


def build():
    entries = {}
    for j, code in enumerate(BASE):
        r = j * 6
        start = (code << r) | (WAVE % (1 << r))
        x = start
        for n in range(32):
            entries[(84 * (1 - n) + r) % 2688] = x >> r
            x = (x << 168) | (WAVE << 84) | WAVE
            for _ in range(84):
                x = (x >> 2) ^ ((x >> 1) | x)
            x %= 1 << (r + 10)
        assert x == start
    return entries


def direct(entries):
    wave = sum(WAVE << (84 * j) for j in range(65))
    for k in range(6, 5377, 6):
        x = (wave % (1 << k)) | (entries[k % 2688] << k)
        assert (x ^ wave) & (1 << k)
        for i in range(k + 10):
            want = (i % 6 != 0) if i < k else (i != k + 4)
            assert x & 1 == want, (k, i)
            x = (x >> 1) ^ (x | (x << 1))


if __name__ == "__main__":
    table = build()
    assert len(table) == 448
    direct(table)
    assert [i for i in table if table[i] == 0x237] == [84]
    assert Counter(Counter(table.values()).values()) == {1: 314, 2: 49, 3: 12}
    print("departure_mod_2688,word_hex")
    for index, value in sorted(table.items()):
        print(f"{index},0x{value:03x}")
