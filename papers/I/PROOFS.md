# Paper I · Results and proofs

[PDF](paper.pdf) · [Statement index](STATEMENTS.md) · [Lean excerpts](LEAN.html) · [Verification scope](../../VERIFY.md)

[Interval comparison](../../proofs/PaperI/Shared/Interval165.lean#L84) · [Each optimum’s own target](../../proofs/PaperI/Shared/Own169.lean#L82) · [Offline view](LEAN.html#interval)

The interval comparison on [page 12](paper.pdf#page=12) combines Ia.3 and Ia.6. The first gives the strict fixed-target order and the second identifies all the shared optima.

## Ten questions

| Question | Main text | Proof |
|---|---|---|
| Must a JEPA optimum predict its own target best? | [p. 12](paper.pdf#page=12) | [p. 12](paper.pdf#page=12) |
| Can the JEPA score tell the future from the past? | [p. 13](paper.pdf#page=13) | [p. 113](paper.pdf#page=113) |
| Can probabilistic JEPA prevent this reversal? | [p. 13](paper.pdf#page=13) | [p. 61](paper.pdf#page=61) |
| Does freezing the JEPA target guarantee transfer? | [p. 8](paper.pdf#page=8) | [p. 35](paper.pdf#page=35) |
| Can JEPA scale its way out of the problem? | [p. 16](paper.pdf#page=16) | [p. 76](paper.pdf#page=76) |
| If one code passes every test, must JEPA? | [p. 12](paper.pdf#page=12) | [p. 12](paper.pdf#page=12) |
| Can a more expressive encoder always rescue JEPA? | [p. 11](paper.pdf#page=11) | [p. 59](paper.pdf#page=59) |
| Can auxiliary losses reliably repair JEPA? | [p. 21](paper.pdf#page=21) | [p. 21](paper.pdf#page=21) |
| Do high average scores make JEPA general-purpose? | [p. 24](paper.pdf#page=24) | [p. 156](paper.pdf#page=156) |
| Does action-conditioned JEPA guarantee good control? | [p. 26](paper.pdf#page=26) | [p. 153](paper.pdf#page=153) |

For the last question the earlier action-conditioned counterexample is cited in the text. The proof here concerns the plan comparison bound.

## Main results

| Main result | Appendix | Statement | Proof | Source |
|---|---|---|---|---|
| [p. 6](paper.pdf#page=6) Common columns and the three fitted scores | B.1 | [p. 64](paper.pdf#page=64) | [p. 64](paper.pdf#page=64) | [B1.1](proofs/B.tex#L77) |
| [p. 7](paper.pdf#page=7) The five contributions to risk | B.3 | [p. 66](paper.pdf#page=66) | [p. 66](paper.pdf#page=66) | [B1.3](proofs/B.tex#L276) |
| [p. 8](paper.pdf#page=8) Worst task risk at optimal prediction | A.2 | [p. 35](paper.pdf#page=35) | [p. 35](paper.pdf#page=35) | [A1.1](proofs/A.tex#L127) |
| [p. 9](paper.pdf#page=9) A sufficient test for coexisting heads | A.3 | [p. 36](paper.pdf#page=36) | [p. 36](paper.pdf#page=36) | [A1.1](proofs/A.tex#L203) |
| [p. 8](paper.pdf#page=8) Why an optimal sequence can oscillate | A.6 | [p. 38](paper.pdf#page=38) | [p. 38](paper.pdf#page=38) | [A1.2](proofs/A.tex#L314) |
| [p. 10](paper.pdf#page=10) A stationary law with a strict reversal | C.19 | [p. 114](paper.pdf#page=114) | [p. 114](paper.pdf#page=114) | [Ia.3](proofs/C.tex#L1046) |
| [p. 11](paper.pdf#page=11) Two gaps, all optimizers and the near-optimal band | A.40 | [p. 59](paper.pdf#page=59) | [p. 59](paper.pdf#page=59) | [Ia.6](proofs/A.tex#L2006) |
| [p. 11](paper.pdf#page=11) Gaussian contraction in eleven steps | A.38 | [p. 54](paper.pdf#page=54) | [p. 54](paper.pdf#page=54) | [Ia.5](proofs/A.tex#L1593) |
| [p. 12](paper.pdf#page=12) Reversibility and the sharp factor of two | B.19 | [p. 80](paper.pdf#page=80) | [p. 81](paper.pdf#page=81) | [B5.1](proofs/B.tex#L1492) |
| [p. 14](paper.pdf#page=14) A scalar price for the best and worst utility | B.34 | [p. 92](paper.pdf#page=92) | [p. 92](paper.pdf#page=92) | [Price](proofs/B.tex#L2433) |
| [p. 14](paper.pdf#page=14) Nonattainment and unrestricted precision | B.20 | [p. 82](paper.pdf#page=82) | [p. 82](paper.pdf#page=82) | [B5.2](proofs/B.tex#L1613) |
| [p. 15](paper.pdf#page=15) Task counts under deployment noise | B.29 | [p. 88](paper.pdf#page=88) | [p. 88](paper.pdf#page=88) | [B6.3](proofs/B.tex#L2085) |
| [p. 17](paper.pdf#page=17) Realizing two scores in one subspace | B.33 | [p. 91](paper.pdf#page=91) | [p. 91](paper.pdf#page=91) | [Recovery](proofs/B.tex#L2362) |
| [p. 18](paper.pdf#page=18) The exact cost of a third requirement | B.35 | [p. 93](paper.pdf#page=93) | [p. 93](paper.pdf#page=93) | [Gap](proofs/B.tex#L2487) |
| [p. 19](paper.pdf#page=19) The convex hull of active gradients | C.11 | [p. 108](paper.pdf#page=108) | [p. 108](paper.pdf#page=108) | [J2.2](proofs/C.tex#L612) |
| [p. 19](paper.pdf#page=19) A common correction after first-order cancellation | C.14 | [p. 110](paper.pdf#page=110) | [p. 110](paper.pdf#page=110) | [J3.2](proofs/C.tex#L758) |
| [p. 22](paper.pdf#page=22) Auxiliary efficiency at the cost incurred | C.8 | [p. 105](paper.pdf#page=105) | [p. 105](paper.pdf#page=105) | [C5.1](proofs/C.tex#L417) |
| [p. 22](paper.pdf#page=22) Selection among many primary minima | D.2 | [p. 116](paper.pdf#page=116) | [p. 116](paper.pdf#page=116) | [G4.1](proofs/G.tex#L92) |
| [p. 23](paper.pdf#page=23) Simultaneous statistical bounds | E.9 | [p. 134](paper.pdf#page=134) | [p. 134](paper.pdf#page=134) | [S1.2](proofs/S.tex#L627) |
| [p. 25](paper.pdf#page=25) The change of sign in expected transfer | E.20 | [p. 147](paper.pdf#page=147) | [p. 147](paper.pdf#page=147) | [S3.2](proofs/S.tex#L1687) |
| [p. 26](paper.pdf#page=26) How plan-score differences control regret | E.24 | [p. 153](paper.pdf#page=153) | [p. 153](paper.pdf#page=153) | [Plans](proofs/S.tex#L2176) |
