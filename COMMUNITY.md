# What would make a lower JEPA loss worth trusting?

[Section 12](papers/I/paper.pdf#page=30) · [Two conjectures](questions/README.md) · [中文](COMMUNITY.zh.md) · [Blank report](community/report.md)

**A first test** — B beats A when each predicts its own future features. Can A predict B's future features more accurately than B does? A paired comparison can answer this for two encoders. A frequency requires a sampling law for environments, training and initialization.

We invite independent studies, including positive effects, reversals, null findings and inconclusive estimates. The paper reports theory only. These protocols are suggestions. The templates contain no observations.

## Before looking at the test set

- Record the loss, horizon, inputs, architecture, target update rule, predictor and deployment information. Distinguish shared, frozen and moving targets. Section 4 studies an exactly shared encoder with affine prediction. Keep native scores separate from common diagnostics on other systems.
- Split by independent source, site, person or trajectory. Keep overlapping clips together. Fix tasks, margins, tolerances, model selection and the training, search, readout and inference budgets. Report dimension, parameters, source counts, hardware, time and actual compute. Record randomness for training and evaluation separately.
- Select one checkpoint per run on calibration data. Freeze its identity, its coexisting heads and their total cost. Compute joint success on this delivery. Never take a different checkpoint for each task.
- Estimate preprocessing, centering, whitening and heads on fitting data. Select layers on calibration data. Keep test labels and unavailable future states out of the selection rule. Identify quantities that can only be bounded, including missing counterfactual outcomes.

## Five studies

### 1 · Change the prediction head

Freeze each encoder at several layers. Compare the installed predictor with a refitted common affine predictor and a separately budgeted nonlinear readout. Repeat on the same sources with reversed time and with a fixed target measuring change. Report covariance spectra, effective rank and whitening method. For singular covariances, disclose any discarded channels or regularization. Which rankings survive refitting?

### 2 · Cross the targets

Choose A and B of equal width. Fit all four affine heads on the same pairs of examples, with present encoder as row and future encoder as column. Report all four mean squared errors per coordinate and the paired differences.

| Contrast | A positive sign means |
|---|---|
| L_AA − L_BB | B wins on the diagonal |
| L_BA − L_AA | A wins on target A |
| L_BB − L_AB | A wins on target B |

All three positive signs give the full reversal. Give simultaneous uncertainty intervals. Include external tasks specified independently of both encoders, such as the displacement of a designated object at a fixed horizon. The four diagnostic fits cannot be combined into a deployed model.

### 3 · Separate width, precision and task count

Vary width in a fixed environment, then in a family with growing background and task dimensions. Cross width with deployment noise. Compare a fixed number, a fixed fraction and all tasks. Report the worst margin, pass count, all-task success and prediction cost per coordinate.

In the [Gaussian family of conjecture 2](papers/I/paper.pdf#page=29) use the floor 1−α². Report feasible excesses divided by σ² on different paths of width and noise. A feasible population witness gives an upper bound on the optimum. Finite test estimates also carry sampling error. With video, name the reference model and report differences from that reference. Keep quantization distinct from Gaussian noise.

### 4 · Trace the weakest task under auxiliary prediction

At matched total cost compare prediction alone, a task-relevant auxiliary and a background-only auxiliary. Use a common primary risk. Report the change in the worst margin and the extra primary loss separately, especially near a zero denominator.

At the same candidate identify nearly active tasks and record each gradient and directional derivative along one feasible update. When estimable, use the local curvature of primary loss to price directions, reporting null directions and uncertainty. If first-order gains cancel, compare realizable curves of the same width, base point and tangent with different accelerations. Use smaller two-sided displacements and fresh data to distinguish curvature from active-set changes, readout changes or fitting noise.

### 5 · Test a static-scene explanation of control

Vary motion, occlusion, action consequences and feedback separately across independent video sources and robot environments. Keep planner, available actions and budget fixed. Remove the representation and replace it with a matched alternative as controls. Match resources, then replicate across architectures and optimizers. Where resets or permitted interventions identify alternative returns, compare errors in plan-score differences with selection errors, regret and closed-loop success. A single logged trajectory can leave counterfactual returns unidentified.

A reproducible extra benefit in dynamic scenes would challenge the claim that JEPA helps only in static settings. Gains confined to low motion still need controls for visibility, planner difficulty, feedback and training coverage.

## How common and how stable?

1. Orient each margin so that a value of zero or above passes. Report its minimum across the tasks of one delivered model. Joint success concerns population scores. Different samples can be classified correctly on different tasks.
2. Report starts, failures, completed runs, checkpoint identities, missing outcomes and exclusions. Estimate frequency under the stated laws. Assess local robustness separately. Give best and worst cases for unresolved runs when they could affect the conclusion.
3. Preserve pairing and shared sources or seeds in uncertainty calculations. Use independent sources and training runs as units where applicable. Report simultaneous intervals for joint decisions and mark unresolved signs. Share permitted source identifiers, protocol, versioned code and aggregate results.

Mathematical refutations must satisfy the full hypotheses of a conjecture. These studies estimate what happens under particular learning and evaluation protocols.