# Learning by Prediction

[中文](README.zh.md) · [Read Paper I](papers/I/paper.pdf) · [Ten questions](#ten-questions-jepa-must-answer) · [Lean 4](VERIFY.md) · [Open problems](questions/README.md)

## Can JEPA lose at its own game?

**Yes. In a stationary Gaussian model, a rival can predict the winner’s own future features more accurately, even when the winner achieves the lowest possible shared JEPA loss.**

Two encoders, A and B, see the same input and produce the same number of features. First, each predicts its own future features. B wins. Now ask both to predict B’s future features. Who wins?

![B beats A on self-prediction. With B’s future features fixed as the common target, A beats B.](figures/targets.svg)

Read the first letter as the encoder of the present and the second as the encoder of the future. Lower error wins.

$$
L_{AB}<L_{BB}<L_{AA}<L_{BA}
$$

A wins on **either** fixed target. We never had to introduce an external task to reverse the ranking.

[Corollary 4.3 · p. 12](papers/I/paper.pdf#page=12) · [Written proof](papers/I/main/global-I.tex#L78) · [Lean proof of the central comparison](proofs/PaperI/Shared/Own169.lean#L82)

<details>
<summary><strong>What does “global” mean here?</strong></summary>

Paper I studies a shared-encoder version of Joint Embedding Predictive Architecture (JEPA). The same encoder describes the present and the future. For each pair we separately fit the best affine predictor under squared loss.

In a stationary Gaussian family satisfying [two strict spectral inequalities](papers/I/main/global-I.tex#L21), B can be **any** global minimizer over all measurable, centered, whitened encoders of a given width. The same A beats every such B on B’s target. For these encoders the conditional means are affine, so more expressive prediction heads cannot improve the four scores.

This result rules out a guarantee based on the loss alone. How often trained networks exhibit this reversal is an [empirical question](COMMUNITY.md).

</details>

### Can JEPA scale its way out?

In a fixed world, enough width can protect every task. But suppose each new feature comes with one new task signal and one new background signal that is easier to predict. In that Gaussian family, **every optimum stays at chance on every task, at every width**.

![In a fixed world all tasks pass once width reaches R plus m. In a growing world every optimum stays at chance.](figures/width.svg)

In the fixed Gaussian world, *R* counts background modes that outrank the *m* task coordinates. We exclude ties between the two blocks in this case. Tasks ask for the signs of future coordinates. The comparison holds at a fixed, attainable accuracy threshold. Width counts output features. The result makes no prediction about scaling training compute.

[Two scaling regimes · pp. 16–17](papers/I/paper.pdf#page=16) · [Exact hypotheses](papers/I/main/scaling.tex) · [What the Lean proof covers](VERIFY.md#questions-5-and-8)

## One model. Many tasks. Finite resources.

Imagine a robot that must spot a slipping cup, predict its trajectory and catch it. Three checkpoints each pass one test. Which one would you put on the robot?

This series asks how likely a learning algorithm is to deliver **one model that meets every requirement** under a fixed resource budget.

$$
\sup_{\mathcal A\in\mathfrak A(B)}
\Pr\!\left[\bigcap_{j=1}^{m}
\{R_j(\widehat f_{\mathcal A})\leq\tau_j\}\right]
$$

Budget *B* limits the learning procedures we can use. Each procedure returns one model with a set of readouts that can run together. Each task has a risk limit. The probability covers the specified randomness in data and learning. This is the series goal. Paper I studies what the objective selects before asking how often training gets there.

![Four research questions. What wins, can training reach it, what survives and what did prediction add?](figures/series.svg)

**I** is available below. **II–IV** are research directions. Can a training run reach a useful solution within budget? Which capabilities remain at deployment? What advantage does prediction give over alternatives with the same information and resources?

## Paper I · What Does a Predictive Objective Select?

*Why JEPA Alone May Not Be Enough for General-Purpose World Models*

**Tianhao (Steins) Chen 陈添豪** · **PearsEVO 梨刻进化** · December 2026

[Full paper and appendices](papers/I/paper.pdf) · [Reader’s guide](papers/I/README.md) · [LaTeX](papers/I/paper.tex) · [References](papers/I/references.bib)

### What we have proved

<details>
<summary><strong>01　Information · When does a frozen target protect a task?</strong></summary>

With squared loss and unrestricted measurable codes and heads, write $a=\mathbb E[F\mid X]$ for the best target forecast and $b=\mathbb E[Y\mid X]$ for the best task forecast. Every representation at the target optimum preserves optimal task risk exactly when $b$ is a measurable function of $a$.

[Full statement](papers/I/main/fixed-target.tex) · [Proof A.2](papers/I/proofs/A.tex#L127) · [Lean guide](proofs/PaperI/FixedTarget/FixedTarget.md)

</details>

<details>
<summary><strong>02　Self-prediction · Can the score tell which way time runs?</strong></summary>

For a stationary pair with shared whitened features, reversing time transposes the cross moment. Its squared Frobenius norm is unchanged. Every optimal affine self-prediction score stays the same, even though the ranking on external forecasts can reverse.

[Time reversal](papers/I/main/time.tex) · [Proof C.18](papers/I/proofs/C.tex#L977) · [Related interval result in Lean](proofs/PaperI/Shared/Interval165.lean#L84)

</details>

<details>
<summary><strong>03　Capacity · What does it cost to protect more tasks?</strong></summary>

In the growing Gaussian family, fix positive deployment noise and an attainable positive gain over chance. The minimum excess prediction loss per coordinate for protecting at least $k$ of $d$ tasks is $\Theta(k/d)$. A fixed list becomes cheap. A fixed fraction retains a positive cost.

[Proof B.13](papers/I/proofs/B.tex#L1091) · [Lean coverage and limits](VERIFY.md#questions-5-and-8)

</details>

<details>
<summary><strong>04　Joint feasibility · Can we trust the average across models?</strong></summary>

For two linear scores on a fixed-rank real projector, one subspace can match or exceed both scores of the convex relaxation. With three equally spaced lines in the plane, a mixture attains $1/2$ on every test. The best single line gets just $1/4$ on its weakest test.

[Two scores](papers/I/proofs/B.tex#L2362) · [Three scores](papers/I/proofs/B.tex#L2487) · [Geometry](papers/I/main/joint-I.tex)

</details>

<details>
<summary><strong>05　Geometry · How much can the weakest task improve?</strong></summary>

Near a unique interior prediction minimum with positive definite Hessian, the best joint margin at excess budget $e$ is $b+\sqrt{2e}\,\rho+o(\sqrt e)$. Here $b$ is the starting margin. The coefficient $\rho$ is the distance from zero to the convex hull of the active gradients in the dual prediction metric. If it vanishes, the second-order terms can decide whether improvement remains possible.

[Regularity assumptions](papers/I/main/local-I.tex) · [First order](papers/I/proofs/C.tex#L612) · [Second order](papers/I/proofs/C.tex#L758)

</details>

<details>
<summary><strong>06　Auxiliary objectives · Which extra target helps?</strong></summary>

In the growing Gaussian example, adding a forecast of the very background already retained by the code leaves every optimum at chance on every task, for any nonnegative weight. When self-prediction is itself the auxiliary objective, an update can aid one task and harm another.

[Weighted risk](papers/I/main/aux-I.tex#L8) · [Lean bound](proofs/PaperI/Shared/Growth170.lean#L25) · [Opposite effects](papers/I/proofs/C.tex#L294)

</details>

### Ten questions JEPA must answer

Each question links to its assumptions in the paper. The last link in each answer leads to the relevant proof.

1. **[Must a JEPA optimum predict its own target best?](papers/I/paper.pdf#page=12)** One rival can beat every global optimum on the optimum’s own target. [Proof, p. 12](papers/I/paper.pdf#page=12)
2. **[Can the JEPA score tell the future from the past?](papers/I/paper.pdf#page=13)** Time reversal preserves every shared affine score. [Proof, p. 113](papers/I/paper.pdf#page=113)
3. **[Can probabilistic JEPA prevent this reversal?](papers/I/paper.pdf#page=13)** Even an exact conditional log score can improve while external forecasts deteriorate. [Proof, p. 61](papers/I/paper.pdf#page=61)
4. **[Does freezing the JEPA target guarantee transfer?](papers/I/paper.pdf#page=8)** Transfer requires a link between the target and task conditional means. [Proof, p. 35](papers/I/paper.pdf#page=35)
5. **[Can JEPA scale its way out of the problem?](papers/I/paper.pdf#page=16)** Width can suffice in a fixed world and fail at every width in a growing one. [Proof, p. 76](papers/I/paper.pdf#page=76)
6. **[If one code passes every test, must JEPA?](papers/I/paper.pdf#page=12)** One rival can pass an entire list of tests that every optimum fails. [Proof, p. 12](papers/I/paper.pdf#page=12)
7. **[Can a more expressive encoder always rescue JEPA?](papers/I/paper.pdf#page=11)** The first result already allows nonlinear encoders of the same width. [Proof, p. 59](papers/I/paper.pdf#page=59)
8. **[Can auxiliary losses reliably repair JEPA?](papers/I/paper.pdf#page=21)** An extra target can reward precisely what the code already keeps. [Proof, p. 21](papers/I/paper.pdf#page=21)
9. **[Do high average scores make JEPA general-purpose?](papers/I/paper.pdf#page=24)** For rational $0<u<1$, the same average pass rate $u$ can yield $u^n$ or $u$ on all $n$ independent task draws. [Proof, p. 156](papers/I/paper.pdf#page=156)
10. **[Does action-conditioned JEPA guarantee good control?](papers/I/paper.pdf#page=26)** The earlier paper gives a counterexample. Paper I bounds regret using errors in plan-score differences. [Proof, p. 153](papers/I/paper.pdf#page=153)

### Mathematics you can verify

**158 pages** · **145 appendix statements with proofs** · **43 Lean source files** · **2 unproved conjectures**

[Find a statement](papers/I/STATEMENTS.md) → [Follow its proof](papers/I/PROOFS.md) → [Inspect the Lean sources](proofs/PaperI) → [Rebuild and audit](VERIFY.md)

The public Lean files cover selected results. The [offline proof reader](papers/I/LEAN.html) also includes excerpts that require separate build environments. Open it locally after downloading the repository. The [two conjectures](questions/Open172.lean) are definitions of propositions. Neither is assumed in a proof.

## Can you prove us wrong?

**Mathematics.** Can the spectral condition behind the first result be weakened? Is there a common leading cost of protecting all tasks as width grows and deployment noise vanishes? The [exact statements](questions/SPEC.md) specify what would refute each conjecture.

**Experiments.** Pick two encoders before inspecting test scores. Fit all four combinations of present and future encoders on common splits. How often does the diagonal winner lose on both fixed targets? Report reversals, agreements and inconclusive comparisons. Try different heads, widths, auxiliary objectives and dynamic robot scenes. Repeated runs estimate how often a mechanism appears under that protocol. A mathematical refutation must satisfy the full hypotheses.

[Five independent studies](COMMUNITY.md) · [Blank reporting template](community/report.md) · [Robotics discussion](papers/I/paper.pdf#page=26)

## Author and citation

**Tianhao (Steins) Chen 陈添豪**, founder and CEO of **PearsEVO 梨刻进化**, an embodied AI company developing autonomous laboratories for scientific and industrial research.

[Personal email](mailto:tianhao.chen.shu@gmail.com) · [University email](mailto:52205500028@stu.ecnu.edu.cn) · [Earlier paper · Why JEPA Can Fail](https://github.com/jsmy-CTH/why-jepa-can-fail) · [Series index](catalog/papers.tsv)

~~~bibtex
@misc{chen2026predictiveobjective,
  author = {Chen, Tianhao},
  title = {What Does a Predictive Objective Select? {Why JEPA Alone May Not Be Enough for General-Purpose World Models}},
  year = {2026},
  note = {Learning by Prediction, Paper I. Working paper},
  url = {https://github.com/jsmy-CTH/predictive-representations/blob/c6924acd92cea509a070635bd7b02580abca08a6/papers/I/paper.pdf}
}
~~~
