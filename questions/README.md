# Two conjectures in Paper I

[Mathematical specifications](SPEC.md) · [Lean 4 definitions](Open172.lean) · [Type and dependency log](Open172.log) · [Community studies](../COMMUNITY.md) · [中文指南](../COMMUNITY.zh.md)

| Statement | Question | Status |
|---|---|---|
| [Conjecture 1, p. 28](../papers/I/paper.pdf#page=28) | Does a dimension-independent compression gap survive under a weaker spectral inequality? | `Open172.CompressionGap` · open |
| [Conjecture 2, p. 29](../papers/I/paper.pdf#page=29) | Is there a common leading price as width grows and additive deployment noise vanishes? | `Open172.JointPrice` · open |

Each entry is a definition of a proposition. Lean checks the expressions and prints their dependencies. No proof is provided. No theorem depends on either conjecture. Their status here concerns this manuscript. We make no priority claim.

## Reading the file

- **Conjecture 1.** `strip` checks the two-dimensional operator bound on every vector and imposes the spectral inequalities. `valid` enforces whitening and the residual bound. In `uniformBound`, `r` is the positive constant δ. It is chosen before the width. A general matrix witness need not arise from nonlinear Gaussian features.
- **Conjecture 2.** `a,b,t,s` stand for α, β, τ, σ. `law` is the joint scalar product measure for all five blocks. `price` uses one encoder at both times, one predictor and one vector of heads. `window` expresses a lower bound for every feasible price and a feasible witness for the upper bound. This avoids assuming attainment or giving an empty feasible set a finite value.

With the repository's Lean toolchain and pinned Mathlib available, run from the root

```sh
lake env lean -DwarningAsError=true questions/Open172.lean
```

The expected output lists two names of type `Prop`. The dependency lists describe the definitions. The 43 files tracked under `proofs/` remain separate.

## 中文说明

两条均为待证猜想。第一条的常数先于维数选择，矩阵反例未必能由高斯编码器实现。第二条同时让宽度趋于无穷、部署噪声趋于零，要求所有路径共享一个有限正系数。每个候选都要用同一码、同一观测和一组可同时部署的读出。两条题面均已检查类型，均无证明。