[Series home](../../README.md) · [中文](README.zh.md) · [158-page PDF](paper.pdf) · [21 proof links](PROOFS.md) · [References](references.bib) · [LaTeX](paper.tex)

[Ten questions about JEPA and world models](paper.pdf#page=2) · [Find a statement and its proof](STATEMENTS.md) · [Proof index](paper.pdf#page=33) · [Verification scope](../../VERIFY.md) · [Interval comparison in Lean](../../proofs/PaperI/Shared/Interval165.lean#L84) · [Equation (4.4) in Lean](../../proofs/PaperI/Shared/Own169.lean#L82) · [Ten answers in Chinese](QUESTIONS.zh.md) · [Proof scope for questions 5 and 8](LEAN.html#growth)

**Test the claims**　[Two unproved conjectures](paper.pdf#page=28) · [Lean definitions](../../questions/Open172.lean) · [Invitation to the community](paper.pdf#page=30) · [Study guide](../../COMMUNITY.md) · [Blank report](../../community/report.md)

# What Does a Predictive Objective Select?

*Why JEPA Alone May Not Be Enough for General-Purpose World Models*

**Tianhao (Steins) Chen 陈添豪 · PearsEVO 梨刻进化**

[Page 2](paper.pdf#page=2) asks what JEPA alone can guarantee and links each answer to its statement and proof. The [introduction](paper.pdf#page=3) shows why the ranking can reverse when we hold the target fixed. Under two strict gap conditions in a stationary Gaussian family, one alternative beats every optimal shared whitened encoder throughout an interval of fixed forecasts, even with refitted affine predictors (p. 12). The paper then tests time reversal (p. 13), increasing width (p. 16) and joint success (p. 24). The proof index starts on page 33. The eleven steps for the Gaussian operator are on pages 55–58. The original selection contains 49 Lean entries. Fourteen come with build files. The remaining 35 use separate research environments.

[Follow a proof to its Lean source](LEAN.html) · [Gaussian appendix](proofs/A.tex)

## Give both models the same question

Suppose you have two ways of describing the same video, A and B. Each description is a list of features. In a **Joint Embedding Predictive Architecture (JEPA)**, the prediction can be a list of future features. In the setting we study here, the same rule describes both the present and the future.

A and B each get a score for predicting their own future features. B makes smaller errors. Does B's description of the present contain better clues about what happens next?

| What we see now | Predict future features A | Predict future features B |
|---|---|---|
| Description A | A on its own target | A on B's target |
| Description B | B on A's target | B on its own target |

**Read down a column.** Keep the future question fixed. Give each description the best predictor of the same allowed kind. How do the errors compare now?

<details>
<summary>Can B lose both columns and still win on its own target?</summary>

Yes. In a family of mathematical models, B beats A when each predicts its own target. Yet A has the smaller error in **both** columns. Comparing the two diagonal cells changes both the prediction target and the information used to predict it.

For readers who want to check the logic, let AA denote the error in the top left cell and use the same convention for the other cells. The ordering `AB < BB < AA < BA` gives exactly this reversal. The mathematical question is whether all four errors can come from the same process with the same prediction rules.

</details>

## What the example establishes

The reversal occurs over an interval of representations in a stationary Gaussian process. The encoder is shared across time. Its outputs have mean zero and identity covariance. Each cell uses its own best affine predictor under mean squared error. The comparison concerns different encoders, and says nothing about how often training visits them.

Here, *alone* asks what follows from the prediction score under the stated constraints. A general-purpose model would need to preserve distinctions across a range of tasks. Success on a fixed task can be informative when we know how that task depends on the target. The reversal shows why a changing target calls for an extra check.

## From a prediction to an action

A robot needs to choose whether to close its gripper now or wait. Even a clear picture of the future may leave it uncertain about which action is better. The [robotics discussion](paper.pdf#page=26) asks how accurately scores must track differences between actions.

[Written proof for one decision](../../proofs/PaperI/PlanScores.md) · [Lean source](../../proofs/PaperI/PlanScores.lean) · [Robotics bibliography](robotics.bib)

## Check the argument

- **What can be guaranteed?** [Section 3](main/fixed-target.tex) gives an exact worst-case limit for a fixed prediction target and a sufficient condition for all installed heads. [Proof guide](../../proofs/PaperI/FixedTarget/FixedTarget.md).
- **How can both columns reverse?** [Section 4](main/changing-target.tex) constructs the stationary law and derives all four errors. [Check the strict inequalities](../../proofs/PaperI/FixedTarget/FourCells.md).
- **What can the robot do?** The decision proof above concerns action scores under an additional assumption about their errors. It does not estimate a robot's success rate.

[Proof coverage and build instructions](../../VERIFY.md)

[Earlier excerpt from Sections 2–4](theory.pdf) · [Earlier robotics excerpt](discussion-preview.pdf)
