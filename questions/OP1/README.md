# Conjecture 1 · Compression gap

[CompressionGap.lean](CompressionGap.lean) proves `OP1Proof.op1 : Open172.CompressionGap` using the [original definitions](../Open172.lean). Under `Open172.strip`, the largest common penalty valid in every positive dimension is

$$
\delta_* = \min\{\lambda^2-s^4,\ a\Delta-2k^2\},
\qquad \lambda=\operatorname{top}(a,b,c),\quad \Delta=\operatorname{gap}(a,b,c),\quad k=(b+c)/2.
$$

[Algebra.lean](Algebra.lean) supplies the trace identities for completing the square. [Bounds.lean](Bounds.lean) bounds the remaining terms for arbitrary admissible contractions. [Sharpness.lean](Sharpness.lean) uses witnesses in dimensions one and two to prove the converse for each coefficient. See `penalties_iff` for the full set of valid pairs and `optimal_gap` for the common penalty. Sharpness concerns the abstract matrix problem. Gaussian realizability is a separate question.

## Verification

With the repository's pinned Lean and Mathlib checkout installed, run from the repository root

```sh
bash questions/OP1/verify.sh
```

The script checks the specification checksum and Mathlib revision, compiles into a temporary directory with warnings treated as errors, checks the conjecture and optimality statements, and audits the axioms of seven theorems.

[Paper](https://doi.org/10.5281/zenodo.25551831) · [Source and algebra generator](https://github.com/isNeil/jepa-compression-gap/tree/bd4c7a990f6663c129292771bf8b0bd32cd589b9/lean)

Neil Wang · [MIT license for the proof code and verification script](LICENSE.txt). AI assistants contributed to proof discovery, formalization, verification and writing.
