# k 树的正常奇染色

**Xuchen Zhang** · AI 辅助研究 · v1.0.0 · 未经同行评议

[看三个点的互动例子](three-dots.html) · [读论文](paper/odd-ktrees.pdf) · [对照原猜想](https://arxiv.org/pdf/2504.20573v1#page=2) · [看 Lean 命题](formal/Original.lean)

三点排成一排，相连两点不能同色。再加一条规则，每个点都要在自己的邻居里找到某种出现奇数次的颜色。只用两色时，中点看到的两个邻居一定同色。给右端第三种颜色就够了。

从 k+1 个两两相连的点开始，每次加一个新点，让它在旧点中恰好连到某 k 个两两相连的点。这样得到的有限图叫 k 树。普通染色正好需要 k+1 色。

**对所有正整数 k，每棵有限 k 树都能在 k+2 色以内满足这两条规则。** 每个 k 都有必须用到 k+2 色的例子，构造来自 Kashima 和 Ozeki。我们的工作给出无高度限制的统一上界与形式化证明。

## 原稿与公开记录

本次发布保留 [12 月 13 日的中文证明](history/2026-12-13-proof.zh.md)、[12 月 14 日的两版英文稿](CHANGELOG.md)和 [12 月 15 日的 18 页论文](paper/odd-ktrees.pdf)。原稿没有署名，署名和分工见[贡献说明](CONTRIBUTIONS.md)。日期记录了本地稿件的形成过程。首次公开这份发布包的时间以平台记录为准。

另一份[公开稿](https://github.com/sparklesviii23/solved-conjectures/blob/6b25919193014257ede4290497b5d483a582be9a/results/graph-theory/kashima-2025-conjecture-6-6-odd-coloring-k-trees/paper.tex)在本次发布前已给出同一全参数上界的证明。本文不主张首证。原稿之后补充的参考资料见[相关工作](PRIOR.md)。

## 从源码核查

解压发布包后，在根目录运行以下命令。需要 Lean 4.33.0 及其自带的 leanchecker、Python 3、POSIX shell 与 shasum，无须 Mathlib。打开互动例子时，用本地浏览器打开 three-dots.html。

```sh
shasum -a 256 -c SHA256SUMS
sh formal/verify.sh
python3 review/check_example.py
python3 review/check_two.py
python3 review/check_witnesses.py
```

读 [Original.lean](formal/Original.lean) 的前四个定义和最后的 `KashimaOzeki.sharp`。可对照[英文量词说明](THEOREM.md)。复验脚本从源文件编译，检查声明所用公理，并在新的内核环境中重放。复杂度界见论文，Lean 中的可执行构造允许穷举。

[相关工作](PRIOR.md) · [人和 AI 的分工](CONTRIBUTIONS.md) · [版本记录](CHANGELOG.md)。[许可条款](LICENSE.md)涵盖本文和代码。欢迎指出定义、推导、编译上的具体问题，或提供更早覆盖同一范围的公开材料。
