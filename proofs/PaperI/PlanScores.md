# I.D01 · Plan scores for a fixed decision

This is an elementary decision bound. The context, goal, candidate set, and continuation rule are fixed. For any set \(A\), take real-valued functions \(s,C\) on \(A\), with smaller values preferred. For fixed \(\lambda>0,\delta,\epsilon\ge0\) write

\[
D(s,C)\iff\forall a,b,\;
|(s(a)-s(b))-\lambda(C(a)-C(b))|\le\delta .
\]

The Lean source uses w, d, e for the three constants. Some algebraic steps have weaker hypotheses. The score is available to the planner. The intervention cost can be unknown. The choice rule is the same across candidates.

- **shift.** Adding any common scalar to all scores preserves \(D\) in both directions. Subtraction cancels it for every ordered pair.
- **regret.** Let \(p\) satisfy \(s(p)\le s(a)+\epsilon\) for every \(a\). Under \(D\), the lower inequality for \((p,a)\) yields \(\lambda(C(p)-C(a))\le s(p)-s(a)+\delta\le\epsilon+\delta\). No minimizer assumption is needed.
- **strictChoice.** If \(\lambda(C(b)-C(a))>\epsilon+\delta\) for every \(b\ne a\), taking \(b=p\) contradicts the preceding bound unless \(p=a\).
- **tieBoundary.** With two plans of costs zero and \(g>0\), both scored zero, \(D\) holds with \(\delta=\lambda g\). Either minimizes the score. Choosing the costly plan attains the error bound with zero optimization error.
- **opposed.** Suppose the complete inputs to a fixed scorer coincide in two contexts with the same plans and goal. For one pair, let \(C_1(b)-C_1(a)\ge g>0\) and \(C_2(a)-C_2(b)\ge g\). If \(D\) holds in both contexts then \(s(b)-s(a)\) and \(s(a)-s(b)\) are each at least \(\lambda g-\delta\). Adding gives \(\delta\ge\lambda g\). This concerns a pair. Another plan may be optimal in both contexts.
- **transfer.** Suppose \(D(s,E)\) holds for estimated costs \(E\) and \(|C(a)-E(a)|\le r\) simultaneously for all candidates. For a pair, inserting both estimates leaves two terms of magnitude at most \(\lambda r\). Thus \(D(s,C)\) holds with tolerance \(\delta+2\lambda r\). This is a deterministic transfer on a joint error event. Coverage and identification must be justified separately.

The statement assumes a bound on pairwise differences. An estimate of latent prediction error alone does not give that bound. No assertion about a whole trajectory, the prevalence of the assumptions, or training dynamics follows from this comparison.
