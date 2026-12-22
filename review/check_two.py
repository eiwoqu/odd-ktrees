"""Standalone exhaustive check of the appendix. Python 3, no dependencies.

Use integer masks and all pairs of exterior rows. The Lean development instead
uses BitVec 4 and a sufficient two-witness condition for flexible relations.
"""
from itertools import permutations, product


def options(i, j, state):
    # i and j are already one-hot. Endpoint order matters.
    u, v = sorted({1, 2, 4, 8} - {i, j})
    z = u | v
    return [
        {(0, 0)},
        {(u, u), (v, v)},
        {(z, i | u), (z, i | v), (j | u, z), (j | v, z), (z, z)},
        {(j | z, y) for y in (i, u, v, i | z)}
        | {(x, i | z) for x in (j, u, v)},
    ][state]


def branch(i, j, s, t):
    return {
        (k ^ p, k ^ q)
        for k in {1, 2, 4, 8} - {i, j}
        for p, a in options(i, k, s)
        for b, q in options(k, j, t)
        if i ^ j ^ a ^ b
    }


def test(i, j, d, s, t):
    new = s + 1 if s == t and s < 3 else 0
    reduced = d + new if not d or not new else 0
    small = options(i, j, reduced)
    real = {(a ^ p, b ^ q) for a, b in options(i, j, d)
            for p, q in branch(i, j, s, t)}
    for x, y in product(range(16), repeat=2):
        if any(a != x and b != y for a, b in small):
            if not any(a != x and b != y for a, b in real):
                raise ValueError((i, j, d, s, t, x, y))


if __name__ == "__main__":
    labels = 0
    for i, j in permutations([1, 2, 4, 8], 2):
        for d in range(4):
            moves = options(i, j, d)
            if moves != {(b, a) for a, b in options(j, i, d)}:
                raise ValueError(("orientation", i, j, d))
            if not any(p != j and q != i for p, q in moves):
                raise ValueError(("start", i, j, d))
            for s, t in product(range(4), repeat=2):
                test(i, j, d, s, t)
                labels += 1
    print(f"oriented_transitions={labels} exterior_row_pairs={labels * 256} failures=0")
