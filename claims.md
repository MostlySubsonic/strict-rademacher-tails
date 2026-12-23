# Claim registry · version 2.3

Section numbers refer to the article. [Proven] denotes a mathematical argument. [Computed] identifies executed checks. The universal claim uses both.

| Status | Statement | Evidence and dependencies |
|---|---|---|
| [Proven] | Atoms at the threshold never win. Equal vectors give the lower bounds. | Article §1, Specification.lean, Witness.lean and exact controls |
| [Proven] | On $[2,3/\sqrt2)$ the supremum is $9/256$. The eight one-minus rows tie at the excluded right endpoint. | §1, Theorem 1 at 2, monotonicity, the eight-sign witness and review/plateau.py. The right-endpoint supremum is not asserted. |
| [Proven] | The inclusive suprema are $1/8$ at $\sqrt3$ and $1/16$ at 2. | §1, Theorem 1 with $t$ increasing to each endpoint, and the vectors with three and four equal coefficients. The second derivation, from published bounds on level-one Fourier weight, supplies no premise. |
| [Proven] | Three simultaneous shorter-list regions suffice. | §§1–2, Lemma 2 and HP.jointReduction with the regions as explicit premises |
| [Proven] | The central estimate and uniform leading gap .073 hold. | §3, Lemmas 3–4 and scalar checks in tables.py |
| [Proven] | Three gains can be paid by one inclusive loss under the squared inequality. | §4, Lemma 5 and HP.threeForOne with its shorter-list premise |
| [Computed] | The entire standardized singleton box is covered. | §4, Proposition 6 and singleton.py, 1,029 and 531 nodes, inclusive losses and the published inputs |
| [Proven] | Projection with matched high rows forces separation for a hypothetical shortest violation. The product estimate requires this distance bound. | §5, Lemmas 7–8, (5), the high-row bounds, the shorter-list restrictions and the normal comparison |
| [Proven] | The last two singleton rows admit the corrected charge even for zero variance. The partition rule uses at least two groups. | §6, leading and general heads, CHECKER.md §4 and formal/Repairs.lean |
| [Computed] | 72 directions and 135 polynomials suffice for the traversal. | §§5–6, directions.py, tables.py, cover.cpp and headers, with per-polynomial counts in expected.log |
| [Computed] | All 170 main roots close with no unresolved box. | §§6–7, 2,715,286 nodes including 1,280,946 spectral leaves, plus a second sign calculation at 224 bits |
| [Proven, computer-assisted] | The three strict endpoints and the half-open intervals hold for arbitrary finite lengths. | §§1–7 together with the three external theorems and executed checks |
| [Computed] | Both nonsign laws beat their budgets and fail a necessary zero condition. | obstruction.py and frequencies.py, exact rationals and Arb |
| [Computed] | The v2 and v2.1 main traces agree byte for byte at both precisions. | review/compare.py and review/main-traces.txt, separate from proof acceptance |
| [Proven in Lean] | Pinned statement, lower witnesses, reductions and local comparisons. | §7 and Formalization.md. The three region proofs remain open in Lean. |

No conjectured reduction, randomized search, prior endpoint calculation or unverified LP solution supplies a premise. No claim is made of certificate minimality or a classification of all equality cases.
