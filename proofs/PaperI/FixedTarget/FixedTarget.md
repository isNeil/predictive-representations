# What does optimal prediction have to preserve?

[Theory PDF, pages 4–5](../../../papers/I/theory.pdf) · [Proof in the manuscript](../../../papers/I/sections/fixed-target.tex) · [Lean](FixedTarget.lean)

## I.T01 · Fixed target, worst task loss

Work in one probability space with square-integrable Euclidean targets. The measurable information in the code is contained in that of the history. For a target W let its optimal history prediction be m. Conditional expectation is the orthogonal projection in the space of square-integrable random variables. Subtracting the two optimal risks leaves the squared norm of m minus its conditional mean given the code. Measurable factorization gives a head that attains each optimal risk. See [RiskA](RiskA.lean), especially optimum, delta and zero_iff.

For the proxy F call its history prediction a. For the task Y call it b. Use a measurable history version V of a as the code. This gives zero proxy excess and leaves task excess equal to the squared distance of b from its conditional mean given V. It witnesses the lower bound at every nonnegative tolerance.

For the matching upper bound, approximate the conditional mean of b given V by a bounded Lipschitz function of V in mean square. The law of V is a regular finite Borel measure in the Euclidean case. [DenseA](DenseA.lean) proves the density step. [DecodeA](DecodeA.lean) pulls it back to the original law and fixes the approximant before shrinking the budget. [LimitA](LimitA.lean) takes the supremum and the right limit. In [FixedTarget](FixedTarget.lean), excess_eq identifies this band with actual differences in optimal risks. worstLimit combines the endpoint, right limit and zero criterion. Its set C may be any family of subfields of the history containing the witness. For all measurable codes choose their generated sigma fields. With the witness excluded, the equality need not follow.

## I.T02 · Same code, installed predictions

Given a fixed proxy predictor p and actual outputs z for the same code, suppose the proxy squared risk is within t squared of the full-history optimum. The proxy excess at the optimal head on this code is at most t squared by orthogonal projection. This is proxyBudget.

For a comparison map g with Lipschitz constant L, predict b from the code by applying g to the conditional mean of a given the code. The triangle inequality bounds the root task excess by the approximation error of g at a plus L times t. Squaring and adding the full-history risk and the squared distance between z and the optimal prediction on the code gives installed. Applying this implication to the given family of outputs and their thresholds yields allTasks. Every target may have a different output dimension. This proof assumes a single deployed family. It does not construct neural networks or certify any parameter budget.

The full formulas are in Theorem 3.1 and Corollary 3.2. [SquareA](SquareA.lean) independently checks the symmetric-law example in Section 3.2. The Gram comparison in Section 3.4 has its own internal proof chain and is outside this export.
