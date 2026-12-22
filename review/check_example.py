"""Check the introduction's two-tree example with integer neighbor counts."""
from collections import Counter

colors = dict(u=1, v=2, z=3, w=2, x=4, y=1, t=3)
steps = [("w", "uz"), ("x", "vz"), ("y", "vx"), ("t", "vy")]
neighbors = {v: set("uvz") - {v} for v in "uvz"}
for a, (b, c) in steps:
    assert a not in neighbors and b in neighbors[c]
    neighbors[a] = {b, c}
    neighbors[b].add(a)
    neighbors[c].add(a)
assert set(colors) == set(neighbors)

def bad():
    out = set()
    for a, vs in neighbors.items():
        d = Counter(colors[b] for b in vs)
        assert colors[a] not in d
        if not any(count & 1 for count in d.values()):
            out.add(a)
    return out

assert not bad()
for a in "uv":
    print(a, sorted(colors[b] for b in neighbors[a]))
neighbors["s"] = {"u", "v"}
for a in "uv":
    neighbors[a].add("s")
for i, expected in ((3, {"u"}), (4, {"v"})):
    colors["s"] = i
    assert bad() == expected
    print("s =", i, "fails at", *bad())
