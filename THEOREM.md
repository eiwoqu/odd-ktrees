# What to check first

Open [page 2 of Kashima and Ozeki](https://arxiv.org/pdf/2504.20573v1#page=2) and [Original.lean](formal/Original.lean) side by side. Start with the first four definitions and the last theorem.

```lean
theorem sharp (k : Nat) (positive : 0 < k) :
    (∀ V E, Tree k V E → Admits V E (k+2)) ∧
    (∃ V E, Tree k V E ∧ Admits V E (k+2) ∧ ∀ n, Admits V E n → k+2 ≤ n)
```

| Mathematical condition | What to inspect |
|---|---|
| A finite simple undirected graph | `Tree` enforces a loop-free symmetric table on a list of vertices. The list is a permutation of a construction order whose entries are distinct. |
| An initial complete graph on k+1 vertices | `Addition.start` requires the size, distinct vertices and all edges. |
| A new vertex has exactly k earlier neighbors forming a clique | In `Addition.add`, the newest vertex is first. Filtering the earlier list with its adjacency row picks out exactly those k vertices. |
| A proper coloring with at most n colors | `Admits` asks for a coloring into `Fin n`. `Valid` makes adjacent vertices different. The map need not use every color. |
| Some neighbor color appears an odd number of times at each nonisolated vertex | In `Valid` the existential color quantifier is inside the vertex quantifier. The filtered list counts the open neighborhood. |
| Every finite k-tree, with no size or height bound | In the first conjunct k is arbitrary and the vertex list and table are universally quantified. |
| The bound is sharp for each k | The second conjunct supplies one example for that k and rules out all smaller palettes on that example. |

Natural-number labels suffice for every finite graph after relabeling. Values of the table and coloring away from the vertex list have no effect. The equivalences `tree_iff`, `valid_iff` and `admits_iff` connect this statement to the internal representation.

## Other claims

[Main.lean](formal/Main.lean) also proves the test for deciding between k+1 and k+2. The verified witness routine can use exhaustive search. Section “Algorithms” in the [paper](paper/odd-ktrees.pdf) gives the separate adjacency-matrix running-time arguments on valid k-tree inputs.

To report a discrepancy, include your Lean version, the first failing command, the relevant definition or page, and a small example if possible. For an earlier proof, please include the date and the exact result or implication.
