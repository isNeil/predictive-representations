# Reading and checking the evidence

[English overview](README.md) · [中文首页](README.zh.md) · [Paper I](papers/I/README.md)

[Paper with appendices](papers/I/paper.pdf) · [Result and proof index](papers/I/PROOFS.md) · [References](papers/I/references.bib)

The [second page](papers/I/paper.pdf#page=2) links ten questions to the statements and proofs. The [index on page 33](papers/I/paper.pdf#page=33) connects the main results to their proofs. The [appendix index](papers/I/STATEMENTS.md) gives separate links to the mathematical statements and proof text. The [claim table](catalog/claims.tsv) identifies associated declarations. These references include supporting lemmas and can recur. Each use depends on the assumptions in the source. The paper also uses written arguments, including the deduction of Corollary 4.3 from the global optimizer characterization and the fixed-column comparison.

The [statement table](catalog/statements.tsv) covers all numbered results in the appendices. The [selected Lean sources](papers/I/LEAN.html) are a subset of the internal checks. The standalone build below covers the modules shipped with it. The two counterexamples J1.2(c) and C2.2(c) disprove the original implications.

## Theorem 4.2 and the Gaussian proof

Open the [offline proof reader](papers/I/LEAN.html) locally, or use the [mapping](catalog/shared.tsv). The PDF and theorem names are also listed in the [appendix catalogue](catalog/appendices.tsv). The Gaussian argument in Ia.5 uses two bases. A single basis would in general be insufficient for the nonsymmetric cross moment.

The [axiom report](catalog/shared-axioms.tsv) covers the 223 requested declarations in these 34 files, including definitions and supporting lemmas. The 81 names across the thirteen Gaussian files are included in this count. The offline reader also displays the 35 archival proof excerpts. Their imports and surrounding environments are outside this build. Of the 49 original entries, 14 have build files here. Both the interval comparison and the comparison on the actual target of every optimum in Corollary 4.3 are included separately.

## Corollary 4.3

The [source](proofs/PaperI/Shared/Interval165.lean#L84) proves the comparison for every minimizer and every angle in the closed interval. The proof imports the [strict angle comparison](proofs/PaperI/Shared/AnglesI.lean) and the [Gaussian characterization](proofs/PaperI/Shared/Final6.lean). It constructs attainable minima for both affine fits on the same law. Lean uses total squared risk. The paper divides by the positive output dimension. The [additional proof of equation (4.4)](proofs/PaperI/Shared/Own169.lean#L82) allows orthogonal changes of coordinates on either side. It constructs the three attained affine minima and compares them strictly for every optimum. The finite list of thresholds following the corollary is a written consequence.

## Questions 5 and 8

[Growth170.lean](proofs/PaperI/Shared/Growth170.lean#L25) uses the multiplier and mass bounds in [NextGrowth.lean](proofs/PaperI/Shared/NextGrowth.lean). The theorem proves a weighted risk bound, attainment and zero energy outside the background at every minimizer. Taking the auxiliary weight to be zero recovers the primary case. It assumes the spectral expansions, prediction residual orthogonality and a feasible background witness with the stated mean and heads. These inputs are justified in Sections 5.6 and 8 and Appendix B. The final independence argument for chance accuracy and the separate noisy task-count bound have their own proofs. This file alone does not formalize the whole Gaussian model or the classification experiment.

## Sections 2–4

[Earlier excerpt](papers/I/theory.pdf) · [Claim index](catalog/results.tsv)

| Claim | Included here | Limits |
|---|---|---|
| [I.T01 and I.T02](proofs/PaperI/FixedTarget/FixedTarget.md) | Conditional means, the exact worst-case limit, the installed heads and the square example | Population risks under a fixed proxy |
| [I.T03](proofs/PaperI/FixedTarget/FourCells.md) | The strict order of the four explicit losses | The process and affine reduction are in the written proof. Their full Lean modules are outside this export. |
| [I.D01](proofs/PaperI/PlanScores.md) | Six declarations about scoring alternative plans | One decision assuming a bound on pairwise score errors |

The full internal chains for the shared dictionary, width benchmark and singular residual operators are also outside this excerpt. Low self-prediction loss alone supplies no bound on action-score errors.

本仓库含固定目标的条件均值定理、同码任务推论、平方任务例子、四格显式风险严格次序和单次决策引理。共同字典、宽度上限、奇异残差算子及四格反转的完整概率构造另有内部证明记录，当前目录没有包含这些部分的全部机证。

## Follow one result

1. For the current discussion see [Section 10.2](papers/I/paper.pdf#page=26). For the earlier excerpt, read [the discussion PDF](papers/I/discussion-preview.pdf) or [its LaTeX source](papers/I/sections/robotics.tex).
2. Find I.D01 in the [claim index](catalog/results.tsv). Check the scope and assumptions against the [written proof](proofs/PaperI/PlanScores.md).
3. Match the six declarations in the [Lean source](proofs/PaperI/PlanScores.lean) to the proof. Each has an axiom audit.

## Check the files

From the repository root with Python 3.9 or later, run

~~~sh
python tools/check_catalog.py
~~~

This checks file references, recorded hashes, declaration names and citations. It does not run Lean.

## Rebuild the Lean examples

[Toolchain](lean-toolchain) · [Mathlib revision](lakefile.toml) · [Dependency and source hashes](lean-dependencies.json)

Lean 4.24.0 is required. The manifest records the Mathlib revision, its eight dependency revisions and hashes of the 43 Lean source files in this package. On a machine with the matching Lean and compiled Mathlib available on LEAN_PATH, run

~~~sh
python tools/check_lock.py
python tools/check_fixed.py
python tools/check_fixed.py --four-cells
python tools/check_shared.py
lean -DwarningAsError=true proofs/PaperI/PlanScores.lean
~~~

The first command checks source hashes and the configured toolchain and revision. With the Mathlib directory as a further argument it also checks Lean's version, the dependency revisions in the Mathlib manifest and the Git revision when available. The proof scripts use fresh output directories, log each compiler invocation and audit the requested declarations. The plan file prints six axiom reports. The local checks used only propext, Classical.choice and Quot.sound.

For a fresh installation with elan, Git and Python, the intended Lake setup is

~~~sh
lake update
lake exe cache get
lake env python tools/check_lock.py .lake/packages/mathlib
lake env python tools/check_fixed.py
lake env python tools/check_fixed.py --four-cells
lake env python tools/check_shared.py
lake env lean -DwarningAsError=true proofs/PaperI/PlanScores.lean
lake env lean -DwarningAsError=true questions/Open172.lean
~~~

The local build used precompiled Mathlib. The fresh download workflow has not been independently tested. The pins above cover this excerpt. The full research archive has separate per-group build environments.

## Build the paper

Use a TeX distribution with latexmk, pdfLaTeX, biblatex, Biber, CJKutf8 and the Arphic gbsn Chinese fonts. The bilingual byline uses the TeX Live fonts and requires no system font files. From the repository root run

~~~sh
cd papers/I
latexmk -pdf -halt-on-error paper.tex
~~~

The master file reads the [introduction](papers/I/main/introduction.tex), the main sections, [proof index](papers/I/proofs/guide.tex), appendices A–E and [bibliography](papers/I/references.bib). The earlier standalone excerpts use the archived sections directory. To build them separately, run the following in the same directory with BibTeX available.

~~~sh
latexmk -pdf theory.tex
latexmk -pdf discussion-preview.tex
~~~

The [robotics sources](papers/I/robotics.bib) support the earlier excerpt. This edition is a working paper. No license has been assigned.

## Open propositions

The [two specifications](questions/README.md) are definitions of unproved propositions, separate from the 43 tracked proof sources. The [log](questions/Open172.log) records their type and dependencies. Section 12 and the [reporting template](community/report.md) propose independent studies. This edition reports no new experimental results.
