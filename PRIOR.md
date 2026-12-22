# Earlier results and scope

## Same statement in an earlier public manuscript

The manuscript [*Odd coloring of k-trees with k+2 colors*](https://github.com/sparklesviii23/solved-conjectures/blob/6b25919193014257ede4290497b5d483a582be9a/results/graph-theory/kashima-2025-conjecture-6-6-odd-coloring-k-trees/paper.tex) in the repository `sparklesviii23/solved-conjectures` gives a proof of the upper bound for all positive k, with no height restriction. It refers to [Kashima’s thesis](https://koara.lib.keio.ac.jp/xoonips/modules/xoonips/download.php/KO50002002-20246410-0003.pdf?file_id=187950#page=59), Conjecture 6.6. This is the same upper bound as in Conjecture 6 of the preprint cited below.

The linked version was public by **16 December 2026 at 01:13:13 UTC** (GitHub public PushEvent `30412401612`, commit `6b25919193014257ede4290497b5d483a582be9a`). This date is an upper bound on the time of first public availability. We have not independently validated that proof. Both approaches discuss obstructions at clique boundaries involving permutations.

This notice supplements the historical manuscripts, which predate our identification of that public work. We claim no priority for the theorem, formalization or algorithms. For this release, the scope of the formal result can be inspected in [Original.lean](formal/Original.lean).

## Original problem, lower bounds and special cases

Numbering follows [Kashima and Ozeki, arXiv:2504.20573v1](https://arxiv.org/abs/2504.20573v1), Conjecture 6. The [journal article](https://doi.org/10.1016/j.dam.2026.03.033) appeared in Discrete Applied Mathematics. The authors give the lower-bound examples, the cases k = 2, 3 and a general upper bound of k + 2⌊log₂ k⌋ + 3. The case k = 1 is the result for trees.

The following public project manuscripts are relevant. The table records their stated ranges. We do not certify their proofs or builds.

| Source | Stated range |
|---|---|
| [math-killer](https://github.com/octopus-sios/math-killer/blob/dce8e2ae4781ca17ae48cc729554f1002b1820c8/results/kashima-ozeki-ktree-odd-coloring/PROOF.md) | Sharp for k = 4, 5 |
| [sniper, six-trees](https://github.com/FlareZ123/sniper/blob/e18a5487a724ee826d16d4462852ff4aecf769fb/problems/kashima-ozeki-odd-ktrees/im-results/eight-color-6-trees-agent79.md) | Sharp for k = 6 |
| [sniper, subset palette](https://github.com/FlareZ123/sniper/blob/e18a5487a724ee826d16d4462852ff4aecf769fb/problems/kashima-ozeki-odd-ktrees/im-results/subset-palette-agent79.md) | k + ⌈log₂ k⌉ + 1 for k ≥ 5 |
| [sniper, height four](https://github.com/FlareZ123/sniper/blob/e18a5487a724ee826d16d4462852ff4aecf769fb/problems/kashima-ozeki-odd-ktrees/im-results/height-four-all-agent65.md) | Sharp for rooted construction height at most four when k ≥ 7 |
| [sniper, further height bounds](https://github.com/FlareZ123/sniper/blob/e18a5487a724ee826d16d4462852ff4aecf769fb/problems/kashima-ozeki-odd-ktrees/im-results/direct-root-leakage-agent65.md) | Includes height at most five for k ≥ 22 and a sufficient bound increasing with k |
