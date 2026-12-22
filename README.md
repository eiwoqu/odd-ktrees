# Sharp odd colorings of k-trees

**A Lean 4 proof of Kashima and Ozeki’s [Conjecture 6](https://arxiv.org/pdf/2504.20573v1#page=2)**

**Xuchen Zhang** · AI-assisted research · v1.0.0 · Not peer reviewed

[Paper (PDF)](paper/odd-ktrees.pdf) · [Statement guide](THEOREM.md) · [Earlier results](PRIOR.md) · [Contributions](CONTRIBUTIONS.md) · [中文说明](README.zh-CN.md)

**Theorem.** For every positive integer k, each finite k-tree has a proper vertex coloring with at most k+2 colors in which some color has odd multiplicity in the open neighborhood of each vertex. The witnessing color can depend on the vertex. For every k there is a k-tree for which k+2 colors are necessary.

Read the [single-file LaTeX source](paper/odd-ktrees.tex). The [original-definition theorem](formal/Original.lean) is `KashimaOzeki.sharp`. Its quantifiers range over a finite vertex list and an adjacency table, with the construction order required by the graph class. The exact-value test is `KTreeGraph.IsKTree.exact_test` in [Main.lean](formal/Main.lean).

## How to read this release

The [18-page manuscript](paper/odd-ktrees.pdf) is the original unsigned 15 December draft. This release also preserves the [13 December Chinese proof](history/2026-12-13-proof.zh.md) and [two earlier English drafts](CHANGELOG.md). For attribution and references, read the drafts together with the [release notes on prior work](PRIOR.md).

A [public manuscript](https://github.com/sparklesviii23/solved-conjectures/blob/6b25919193014257ede4290497b5d483a582be9a/results/graph-theory/kashima-2025-conjecture-6-6-odd-coloring-k-trees/paper.tex) stated the same all-k upper bound before this release. We make no claim of priority. The lower-bound examples are due to Kashima and Ozeki.

## Proof map

| Argument in the paper | Companion Lean sources in `formal/` |
| --- | --- |
| Lower bound, small k and assembly | `Graph.lean`, `Tree.lean`, `TwoTree.lean`, `Results.lean`, `Main.lean` |
| Incidence tree, oriented branches and initial coloring | `Incidence.lean`, `Orientation.lean`, `RootAtlas.lean` |
| Branch induction and local alternatives | `Composition.lean`, `Fork.lean`, `Reduction.lean` |
| Branching face | `FaceStep.lean`, `FaceAtlas.lean` |
| New vertex with zero row | `ZeroStart.lean`, `ZeroExit.lean`, `ZeroFinish.lean`, `OneNeighbor.lean` |
| New vertex with nonzero row, missing color off the bag | `GoodBag.lean` |
| Missing color on the incoming face | `Changes.lean`, `Baseline.lean`, `Trials.lean`, `Multi.lean`, `OddCount.lean`, `Sole.lean` |
| Executable value and witness | `Greedy.lean`, `Exact.lean`, `Witness.lean`, `Solver.lean`, `Original.lean` |

## Reproduction

Run these commands in the extracted directory. The Lean script needs Lean 4.33.0 and its bundled `leanchecker`. Put both on PATH or set `LEAN` to the absolute path of the compiler. Only the Lean and Python standard libraries are used.

```sh
shasum -a 256 -c SHA256SUMS
sh formal/verify.sh
python3 review/check_example.py
python3 review/check_two.py
python3 review/check_witnesses.py
```

The verification script compiles 44 modules from source, audits the declarations listed in `Audit.lean`, runs `leanchecker --fresh -v Original` and compares the output of `Demo.lean` with the supplied examples. The Python programs check the figure, the two-tree transition table and the example colorings.

The verified coloring routine may use exhaustive search. The polynomial running times concern the algorithms in the paper and are proved there separately.

See the [roles and verification scope](CONTRIBUTIONS.md), [version history](CHANGELOG.md) and [licenses](LICENSE.md).
