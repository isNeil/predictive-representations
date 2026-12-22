# I.T03 · Can the diagonal winner lose both columns?

[Theory PDF, pages 7–8](../../../papers/I/theory.pdf) · [Full derivation](../../../papers/I/sections/changing-target.tex) · [Lean](FourCells.lean)

Use angle t for encoder A and u for B. The first index is the present encoder, the second the future target. Each head is an independently refitted population-optimal affine predictor. Section 4 constructs a stationary Gaussian process with identical frame marginals and computes the cross moment between the codes. Each loss per coordinate is one minus the square of q in [AnglesI](AnglesI.lean).

Let a be positive, b greater than c, c positive, and a at least c. Take t strictly less than u in the closed interval from zero to half the arctangent of (b minus c) divided by a, with the division inside the arctangent. For realization by the stated law the block cross moment must also be a strict contraction.

1. DirectionI.columns at future angle u gives `AB < BB`.
2. DirectionI.path and DirectionI.diagonal give `BB < AA`.
3. DirectionI.columns at future angle t gives `AA < BA`.

Thus B wins the comparison of own targets. A wins when either column is held fixed. PredictiveGeometry.FourCells.reversal checks the three strict loss inequalities together. Its inputs are the scalar parameters and angles. The local export checks the analytic comparison given the explicit loss function. The full stationary-process construction and reduction from fitted heads are proved in the manuscript. Their separate Lean dependency tree is outside this excerpt.
