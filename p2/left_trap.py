"""Exact finite-horizon test for T35 gap words, using only Python integers.

Bit 0 is the earliest time in a column, or the closest cell in a row.
At an event the next block is long (10), or short then long (6+10).
The final block may overshoot n. Distinct paths may share a prefix.
"""
import argparse


def paths(n):
    if n <= 0:
        yield 0
        return
    for length, events in [(10, 1), (16, 1 | (1 << 6))]:
        block = ((1 << length) - 1) ^ events
        for suffix in paths(n - length):
            yield block | (suffix << length)


def reconstruct(column, n):
    # At the first column the center may be replaced by zero:
    # on odd steps column -1 is already one.
    right = row = 0
    for j in range(n):
        row |= (column & 1) << j
        right, column = column, (column >> 1) ^ (column | right)
    return row


def forward(row, n):
    column = 0
    for t in range(n):
        column |= (row & 1) << t
        row = (row >> 1) ^ (row | (row << 1) | (t & 1))
    return column


def check(n):
    mask = (1 << n) - 1
    best = n + 1
    count = 0
    for column in paths(n):
        count += 1
        row = reconstruct(column, n)
        if forward(row, n) != column & mask:
            raise ArithmeticError((n, column, row))
        if row.bit_length() < best:
            best = row.bit_length()
            witness = column & mask
    print(f'{n:3} {count:8} {best:4} {witness:#x}')
    return best


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('horizons', nargs='*', type=int, default=[100, 130, 160, 180, 200])
    args = parser.parse_args()
    print('  n    paths  min column_minus_one_hex')
    for n in args.horizons:
        if n < 1:
            parser.error('horizons must be positive')
        check(n)
