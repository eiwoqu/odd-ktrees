"""Check every logged coloring from its vertex/colour pairs, outside Lean.

The examples are cliques and the Kashima--Ozeki tight family. In the
latter family, each extra vertex copies the one missing clique color if
only k+1 colors are used, so the old center k sees every other color twice.
This proves the lower bound without trusting the solver's search.
"""
import ast
from collections import Counter
from itertools import combinations
from pathlib import Path
import re


def check(lines):
    seen = set()
    want = {(label, k) for label in ('clique', 'sharp') for k in range(1, 11)}
    want.update({('sparse-labels', 2), ('reordered', 6)})
    vertices = 0
    for text in lines:
        m = re.fullmatch(r'(\S+) k=(\d+) optimum=(\d+) vertices=(\[.*\]) colors=(\[.*\])', text)
        if not m:
            raise ValueError(text)
        label, k, n, vs, cs = m.groups()
        k, n = int(k), int(n)
        names, colors = ast.literal_eval(vs), ast.literal_eval(cs)
        if (label, k) not in want or (label, k) in seen:
            raise ValueError(('unexpected input', label, k))
        seen.add((label, k))
        base = {17, 3, 101} if label == 'sparse-labels' else set(range(k + 1))
        tight = label in ('sharp', 'reordered')
        target = k + 1 + int(tight)
        neighbours = {x: set() for x in base}
        for u, v in combinations(base, 2):
            neighbours[u].add(v)
            neighbours[v].add(u)
        if tight:
            for x in range(k):
                new = k + 1 + x
                neighbours[new] = base - {x}
                for y in neighbours[new]:
                    neighbours[y].add(new)
        if len(names) != len(colors) or len(names) != len(neighbours) or set(names) != set(neighbours):
            raise ValueError(('invalid vertices', label, k))
        if n != target or set(colors) != set(range(target)):
            raise ValueError(('palette', label, k))
        c = dict(zip(names, colors))
        for u, adj in neighbours.items():
            counts = Counter(c[v] for v in adj)
            if c[u] in counts or not any(x % 2 for x in counts.values()):
                raise ValueError(('invalid open neighborhood', label, k, u))
            vertices += 1
    if seen != want:
        raise ValueError(('missing', want - seen))
    return len(seen), vertices


if __name__ == '__main__':
    log = Path(__file__).resolve().parents[1] / 'formal' / 'examples.log'
    rows = log.read_text(encoding='utf8').splitlines()
    if not rows[-1].startswith('PASS:'):
        raise ValueError('incomplete log')
    count, total = check(rows[:-1])
    print(f'witnesses={count} vertices_checked={total} failures=0')
