# Paper I / Open extensions v1 / 2026-12-22

These conjectures are open in this manuscript. They add no hypothesis to a proof. Neither is one of the 85 earlier specifications. Identifiers refer to Open172.lean. The references below concern motivation, not proof dependencies.

## OP1 v1 · Open172.CompressionGap

For all real a,b,c,s with 0<c<b, a≥c, 0≤s<1 and operator norm of [[a,b],[-c,0]] at most s, set Δ=√(a²+(b−c)²), λ=(a+Δ)/2, μ=(a−Δ)/2 and k=(b+c)/2. Assume aΔ>2k² and s²<λ≤√2 s². There exists a real δ>0 (before choosing d) such that for every positive integer d and all real d×d U,V,R,H with UᵀU+VᵀV+RᵀR=I and ‖H‖op≤s², the matrix C=λUᵀU+μVᵀV+k(UᵀV−VᵀU)+RᵀHR satisfies ‖C‖F²+δ(‖V‖F²+‖R‖F²)≤dλ².

This extends the estimate behind §4, allowing every contraction of the indicated size on the residual coordinates. H need not be a Gaussian compression. A witness with positive outside mass and nonpositive deficit, or ratios of deficit to positive mass with infimum ≤0 at ONE parameter tuple, suffices to disprove it. A disproof need not disprove the Gaussian assertion. A positive result for fixed d only or an estimate when λ²>2s⁴ leaves the question open. Equality s²=λ is excluded.

## OP2 v1 · Open172.JointPrice

For every 0<β<α<1 and 0<τ<arcsin(β)/π, there is a finite real L>0 such that for every η>0 there exist n∈ℕ and t>0 such that for all integers d≥1 with d≥n and 0<σ<t, every feasible price is ≥(L−η)σ² and some feasible price is ≤(L+η)σ².

For each d use five independent standard Gaussian d-vectors A,B,ξ,ζ,G and A′=αA+√(1−α²)ξ, B′=βB+√(1−β²)ζ. One measurable f(A,B) in ℝᵈ, mean zero and covariance I, also produces Z′=f(A′,B′). One real d×d matrix M predicts Z′ from Z=f(A,B). One measurable vector of binary heads h reads only W=Z+σG. For each j require P(h(W)ⱼ=1{B′ⱼ≥0})≥1/2+τ. The feasible price is E‖Z′−MZ‖²/d−(1−α²) for one such triple. Explicit integrability guards against totalized integrals. The two inequalities express a joint limit of an infimum, without postulating its attainment. The zero-intercept predictor loses no generality for centered outputs. Heads see neither future nor clean code.

Theorem B.13 and §5 give bounds at fixed noise. Different certified subsequential limits, a divergent normalized infimum on one path, or failure of feasibility arbitrarily far into the joint regime would refute the proposed limit. Comparing two particular encoders or training runs cannot do so. Neither a fixed-d limit nor a limit with fixed σ settles this claim. The question imposes no continuity, finite-parameter or algorithmic constraint on f or h.