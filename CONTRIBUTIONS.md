# People, tools and checks

**Xuchen Zhang** initiated and directed the research, requested continued work through stalled cases, asked for checks against earlier literature and coordinated release preparation. AI systems developed much of the mathematical argument and produced most of the text and code. The project lead has not personally checked every proof step.

- OpenAI models in Codex worked on the mathematical argument, wrote Lean code, ran checks and revised the manuscript.
- Kimi and GLM participated in exploratory work on intermediate cases. The research log contains both successful and failed attempts.
- Claude Opus 5.5 assisted with the English manuscript. Codex subsequently edited the exposition and checked it against the formal development.
- Lean 4.33.0 checks the formal statements. The Python scripts provide additional finite checks.

The attribution of the lower-bound construction and the related special cases is described in [Prior work](PRIOR.md). The paper has not been peer reviewed. The Lean checks cover the stated formal results, including the sharp bound. They do not verify the prose line by line, the running-time analysis in the paper or any priority claim.
