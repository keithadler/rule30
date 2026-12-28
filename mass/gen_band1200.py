"""Extend the verified edge band and generate 100-step rewind schedules."""
import ast
import re
from pathlib import Path
from gen_history import edge


def generate():
    src = Path(__file__).with_name('Edge1100.lean').read_text()
    states = ast.literal_eval(re.search(r's1100 : List Nat := (.*)', src)[1])
    age = 4704
    print('import Edge1100\nopen HeadBand\nnamespace History')
    for i in range(1101, 1201):
        u = {2*x+b for x in states for b in (0, 1)}
        d = 0
        while True:
            v = {edge(x) for x in u}
            if u == v:
                break
            u = v
            d += 1
        d = max(d, 1)
        age += d
        states = sorted(v)
        print(f'def s{i} : List Nat := {states}')
        print(f'theorem g{i} : Good {i} {age} s{i} := step g{i-1} {d} s{i} (by decide) (by decide +kernel)')
    prev = {edge(x): x for x in states}
    assert len(prev) == len(states)
    paths = []
    for v in states:
        q = 0
        route = []
        for _ in range(100):
            w = bin(v)[2:][::-1]
            q, p, k = min((p+len(t)+1, p, k) for k, t in enumerate(('010', '011110'))
                          if (p := w.find(t, q)) >= 0)
            assert q <= 1100
            route.append((p, k))
            v = prev[v]
        paths.append(route[::-1])
    print('def outerPaths : List (List (Nat × Nat)) := [')
    print(',\n'.join('  '+str(path) for path in paths)+']')
    print('end History')


if __name__ == '__main__':
    generate()
