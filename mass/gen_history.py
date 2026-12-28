"""Generate the 500-bit edge certificate and 44 inverse steps for Lean."""
import ast
import re
from pathlib import Path


def edge(x):
    return (x >> 2) ^ ((x >> 1) | x)


def schedule(s, u):
    v = u
    for _ in range(44):
        v = edge(v)
    a = []
    q = 0
    for _ in range(44):
        w = bin(v)[2:][::-1]
        q, p, k = min((p+len(t)+1, p, k) for p in range(q, 498)
                      for k, t in enumerate(('010', '011110')) if w.startswith(t, p))
        assert q <= 500
        a.append((p, k))
        v = next(x for x in s if edge(x) == v)
    assert v == u
    return a[::-1]


def generate():
    base = Path(__file__).parent.joinpath('HeadBand.lean').read_text()
    s = ast.literal_eval(re.search(r's400 : List Nat := (.*)', base)[1])
    age = 1440
    print('import HeadBand\nopen HeadBand\nnamespace History')
    for i in range(401, 501):
        u = {2*x+b for x in s for b in (0, 1)}
        d = 0
        while True:
            v = {edge(x) for x in u}
            if u == v:
                break
            u = v
            d += 1
        d = max(d, 1)
        age += d
        s = sorted(v)
        print(f'def s{i} : List Nat := {s}')
        print(f'theorem g{i} : Good {i} {age} s{i} := step g{i-1} {d} s{i} (by decide) (by decide +kernel)')
    print('def routes : List (List (Nat × Nat)) := [')
    print(',\n'.join('  '+str(schedule(s, u)) for u in s)+']')
    print('end History')


if __name__ == '__main__':
    generate()
