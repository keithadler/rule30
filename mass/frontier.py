"""Enumerate B35 columns. Show every change of minimum-mass leader."""
def accepts(y, h):
    """Independent forward check with the official zero-wall update."""
    last = None
    for t in range(h):
        if y & 1:
            if t == 0 or t - last >= 10:
                return False
        else:
            if t and t - last not in (6, 10):
                return False
            last = t
        y = (y >> 1) ^ (y | (y << 1))
    return True


def scan(limit):
    active = [(0, 0, 0, 0)]  # next reset time, packed column, seed, mass
    old = None
    print("h mass ties leader previous_leader")
    for t in range(limit):
        nxt = []
        for reset, column, seed, mass in active:
            if t != reset:
                column |= 1 << t
            r, c = 0, column
            for _ in range(t):
                r, c = c, (c >> 1) ^ (c | r)
            seed |= (c & 1) << t
            mass += c & 1
            for q in ((t+6, t+10) if t == reset else (reset,)):
                nxt.append((q, column, seed, mass))
        active = nxt
        low = min(v[3] for v in active)
        seeds = {y for _, _, y, m in active if m == low}
        leader = min(seeds)
        if leader.bit_count() != low:
            raise ArithmeticError("mass mismatch")
        if old is not None:
            if accepts(old, t+1) != (leader == old):
                raise ArithmeticError("leader retention mismatch")
        if leader != old:
            print(t+1, low, len(seeds), leader, old, flush=True)
        old = leader

if __name__ == '__main__':
    import sys
    scan(int(sys.argv[1]) if len(sys.argv) > 1 else 90)
