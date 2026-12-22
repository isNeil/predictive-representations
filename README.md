# Learning by Prediction

[中文](README.zh.md) · [Paper I · PDF](papers/I/paper.pdf) · [Ten questions about JEPA](papers/I/PROOFS.md#ten-questions) · [Lean verification](VERIFY.md) · [Community studies](COMMUNITY.md)

**When a model gets a better prediction score, what has it learned about the world?**

A cup is sliding toward the edge of a table. You pause the video. A new model makes smaller prediction errors than the old one. Would you trust it more to catch the cup?

<details>
<summary>What would you ask before handing it the controls?</summary>

**What did the models have to predict?** The new model might be excellent at predicting the color of the cup. You need to know where the cup will be when the gripper arrives.

Give both models the same video and the same question about the cup's position. Let each use the same resources to answer. Then ask a second question. If the gripper moves now, will the cup tip over? Getting the first answer right can still leave the second one open.

</details>

The same question comes up in language. If a model gets better at predicting the next word in a conversation, can it tell you who promised what to whom?

A model has limited room to store what it sees. We call the information it keeps its *representation*. Across this series, we ask how likely it is that **one model**, trained with limited data and computing time, can meet **all the requirements** we set for it.

## Four questions behind one model

1. **What gets rewarded?** Could two models earn the same score while keeping different clues about the future?
2. **What can training reach?** If a useful model exists, how often can training find it within budget?
3. **What do we keep?** If a model picks up one skill and loses another, which version can we actually put to work?
4. **What did prediction add?** Given the same information and resources, could another way of learning do as well?

## Paper I

**What Does a Predictive Objective Select?**  
*Why JEPA Alone May Not Be Enough for General-Purpose World Models*

Tianhao (Steins) Chen 陈添豪 · PearsEVO 梨刻进化

In the version of JEPA (Joint Embedding Predictive Architecture) we study, a model helps define the target it has to predict. A better score can mean that the target got easier. How can we tell whether the model also got better at answering a question we chose in advance?

**Even when the global winner sets the question, a rival can answer it better.** In a stationary Gaussian family with two strict spectral gaps, the same rival predicts every optimal code’s own future features more accurately. Both predictors get their best affine fit. [Read Corollary 4.3](papers/I/paper.pdf#page=12).

**Can JEPA scale its way out of the problem?** Width can be enough in a fixed world. In a growing Gaussian family, each extra coordinate comes with one new task signal and one more predictable background signal. Every optimum retains only background. With positive deployment noise and a fixed attainable accuracy gain, protecting a fixed number of tasks becomes cheap per coordinate. Protecting a fixed fraction still has a positive cost. [Compare the two regimes](papers/I/paper.pdf#page=16).

[Compare the same two models on a fixed question](papers/I/README.md) · [Read the robotics discussion (PDF)](papers/I/paper.pdf#page=26)

[Read the paper and appendices (158-page PDF)](papers/I/paper.pdf) · [Audit the proof of the score reversal](proofs/PaperI/FixedTarget/FourCells.md)

The draft includes a positive result, too. With a fixed target, we can say exactly which task predictions survive perfect prediction. The paper also gives a global optimum result, a test for simultaneous tasks, and a finite-sample comparison in which sharing can help or hurt. The proof files included here cover selected claims.

## Paper I resources

[中文](README.zh.md) · [Paper I (PDF)](papers/I/paper.pdf) · [Overview](papers/I/README.md) · [Proof index](papers/I/PROOFS.md) · [Paper to Lean](papers/I/LEAN.html) · [Proofs and checks](VERIFY.md)

[Ten questions about JEPA and world models](papers/I/paper.pdf#page=2) · [Find a statement and its proof](papers/I/STATEMENTS.md) · [Proof index](papers/I/paper.pdf#page=33) · [Verification scope](VERIFY.md) · [Interval comparison in Lean](proofs/PaperI/Shared/Interval165.lean#L84) · [Equation (4.4) in Lean](proofs/PaperI/Shared/Own169.lean#L82) · [Ten answers in Chinese](papers/I/QUESTIONS.zh.md) · [Proof scope for questions 5 and 8](papers/I/LEAN.html#growth)

**Test the claims**　[Two unproved conjectures](papers/I/paper.pdf#page=28) · [Lean definitions](questions/Open172.lean) · [Invitation to the community](papers/I/paper.pdf#page=30) · [Study guide](COMMUNITY.md) · [Blank report](community/report.md)

[Earlier work · Why JEPA Can Fail](https://github.com/jsmy-CTH/why-jepa-can-fail) · [Paper index](catalog/papers.tsv)
