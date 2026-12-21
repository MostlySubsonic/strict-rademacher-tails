# Sources and attribution · 20 December 2026 · version 2.2

The numbers below match the bibliography. I checked the linked papers and articles against the relevant passages. Dates for revised works distinguish versions. The supplied priority review prompted this attribution pass. Its novelty assessment supplies no premise, and this pass does not establish priority. The historical ledger remains in the frozen v2.1 release. No third-party computation in the background literature is assumed in this proof.

## External probability inputs

* [2] [Bentkus and Dzindzalieta, Theorem 1.1](https://arxiv.org/pdf/1307.3451). The sharp comparison is inclusive with constant 1/(4 times the standard normal upper tail at √2). Equation (1) uses the weaker rounded constant 3.18, certified by the checker.
* [8] [Hollom and Portier, journal text](https://api.repository.cam.ac.uk/server/api/core/bitstreams/a5fb1ce8-bf6a-417b-91c8-3f7375f1c951/content), [publisher](https://doi.org/10.1002/rsa.70024). Theorem 1.3 on page 2 gives inclusive two-sided lower bounds. Halving at the five positive thresholds gives the one-sided loss table in §4. Problem 1 and Conjecture 6.1 on page 21 use strict one-sided upper tails. See also §§2–3, in particular Lemmas 3.3–3.4 for pairing and exceptional neighborhoods.
* [11] [Keller and Klein, v4](https://arxiv.org/pdf/2006.16834v4). Theorem 1.2 gives the strict upper tail at one by symmetry. Problem 9.1 asks about the whole function. In §5 compare Lemma 5.2 and Claim 5.3, especially (55), for two-sign elimination and the variance spent before the stop. Section 4, (44)–(47), gives the unshifted product estimate in an equivalent piecewise form and the positive-product lower estimate before the first zero. These methodological comparisons are reproduced where used.

## Problem history and conditional estimates

* [14] George Lowther, [Rademacher concentration inequalities](https://almostsuremath.com/2023/10/08/rademacher-concentration-inequalities/), 8 October 2023. Conjectures 5 and 7 and Lemma 6 give the central formulation, equal-sign examples, monotonicity reduction and the interval ending just before 3/√2. The central mass 119/128 gives the one-sided value 9/256. Equations (13)–(14) compare gains and losses for an inclusive event. Lemma 17 uses a first crossing for a relative bound. The article derives its own quantitative condition (3).
* [15] George Lowther, [Tomaszewski’s conjecture](https://almostsuremath.com/2023/10/21/tomaszewskis-conjecture/), 21 October 2023, (8)–(10) and adjacent proof. The all-plus reflection and common shift of two coefficients precede the shift of k+1 coefficients here.
* [1] Robert Barritz. The initial *Aggregate Head Layers for the Strict √2 Rademacher Upper Tail* was released on 15 September 2026. Lemma 2.1, Proposition 3.1 and Theorem 4.1 treat symmetric thresholds, averaged partitions and the earlier cutoff a₈² ≥ 23/200. An update dated 16 September was posted on 17 September. The revision *Coefficient Regimes and Tail Compensation for Rademacher Sums at √2* is dated 10 October 2026, candidate 2.0-candidate.2. The [Hexagon record](https://hexagonmath.org/2612.03467v1) was posted 17 December. The numbering below refers to the [revised paper](https://hexagonmath.org/pdf/2612.03467v1).
  * Section 5 charges actual gains against losses on the same remainder, including a two-gain argument. Lemma 6.1 is the uniform case of Lemma 7, including atoms and zero variance. Proposition 7.1 tests the actual head sum and averages partitions with no fixed positive position. Corollary 7.2 gives cost 21 for the layer of 28 pairs. This paper allows unequal matching weights and fixes some positions in the partition test. Compare §2.2 for coupled signed steps.
  * Theorem 4.1 treats at most six nonzero coefficients when a₁+a₂+a₃−a₄ < √2, with an exception only for the inclusive version. Theorem 8.1 gives the written argument for a₈² ≥ 43/400. Theorem 9.1 uses quadrature with error bounds for max |aᵢ| ≤ 6/25. The quadrature has not been rerun here.
  * Theorems 2.1–2.2 have analytic and certificate premises. They cover a₃ ≥ 0.41, or a₃ ≥ 0.40 with a₁+a₂+a₃−a₄ ≥ √2, including equality. Section 10 reports another conditional cover for a₈ ≥ 0.30 with a 9,173-node middle tree. The inclusive version needs strictly positive remaining variance after eight entries. These are restricted claims. No acceptance of external certificates is inferred from their hashes.
* [3] [Dvořák and Klein, v4](https://arxiv.org/pdf/2104.10005v4), §3.3.2, obtain recursive lower estimates by conditioning on the largest coefficient. Section 6 here computes upper estimates.

## Central interval

* [12] [Kleitman, 1966](https://www.sciencedirect.com/science/article/pii/S0021980066800273/pdf), the even-diameter theorem. [9] [Huang, Klurman and Pohoata](https://arxiv.org/pdf/1812.05989), Theorem 1.1 for both parities and its proof in §2. At diameter n−2, their distance weight at n−1 is 1 and at n is 1 for even n and 0 for odd n. The inertia proof in Lemma 3 is this specialization.
* [4] [Dzindzalieta, Juškevičius and Šileikis](https://arxiv.org/pdf/1111.6332), Theorem 1.1, [journal record](https://doi.org/10.1137/110834913). For 1 < x ≤ 2 the comparison walk has length 2 floor(n/2). Letting x decrease to one gives a strict event and the central binomial bound by symmetry. The further merging and Jensen argument here converts that length bound to a function of the squared norm. No priority claim is made for the binomial bound or its spectral proof.

## Fourier comparison and related work

* [18] [Rudelson and Vershynin](https://arxiv.org/pdf/1003.2990), proof of Theorem 4.2 at (4.6). Squared lattice distance controls a product of absolute cosines. The separation used in Lemma 8 comes from the sign count and projection for a specified direction.
* [6] [Fang and Huang](https://arxiv.org/pdf/2610.40486), 29 October 2026. Lemmas 2.2–2.4 use cosines and moments for a positive-part problem. Section 3 proposes higher degree for density 1/16.
* [13] [Maxwell Koegler, aiXiv index](https://aixiv.online/abs/2612.02600). The 7 December revision of the 3 December preprint uses trigonometric majorants, squared-coordinate concavity, signs, grouped small coefficients and subdivision. See Lemmas 3.1 and 7.2 and §§7–8 of the paper.
* [7] [Kias Henry, aiXiv index](https://aixiv.online/abs/2612.03919), 12 December 2026. Sections 3–5, especially Lemmas 4.1, 5.1 and 5.3, give the log-cosine derivative after rescaling, dual bounds and sign parity. The two aiXiv links are index entries. I checked the underlying manuscripts for the methods. Neither computation was rerun.
* [10] [Javanmard, Mirrokni and Woodruff](https://arxiv.org/pdf/2612.11578), 7 December 2026. Appendices I.3–I.4 use Jensen on a negative cosine lobe and a fourth-power multiplier. The multiplier here enforces the squared norm.

## Why the witnesses suffice only for lower bounds

* [16] [Pinelis, Proposition 1](https://arxiv.org/pdf/1204.1761) treats an inclusive upper tail. [5] Edelman's [first version](https://arxiv.org/pdf/2508.13226v1) includes an equal-weight claim and a strict-tail corollary. The [second](https://arxiv.org/pdf/2508.13226v2) changes the objective to mid-quantiles. [17] [Pinelis's comment, v3](https://arxiv.org/pdf/2509.02410v3) distinguishes a false claim in the first version from a defective proof in the second. The endpoint argument assumes no equal-weight principle.

## Verification history

The reported separate Claude rerun concerns v1. The independent AI audit of v2 prompted the five corrections in v2.1. The later attribution review concerned the manuscript. None of these reviews constitutes human mathematical review, formal verification of the three regions, or a theorem of priority.
