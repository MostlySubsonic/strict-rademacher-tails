# Formal scope

Versions 2.2 and 2.3 carry the 29 Lean modules and all pinned statements over from v2.1 unchanged. The interval extension in §1 is a paper corollary. It does not appear as a new Lean target.

[Proven in Lean] Specification.target defines the supremum using Fin n → Bool, real coefficients with energy exactly one and a strict comparison. The equality to HP.Conjecture61 is definitional. The same independent expression rejects mutation to a non-strict event or replacement of 9/256 by 8/256. A false hit count including a tie is rejected separately. The 28 v2 source modules, including Joint, are unchanged. Replay rebuilds them and the new Repairs module. The historical conditional cover combinators do not supply the three regions.

[Proven in Lean] The module formal/Joint.lean defines Three xs as all three scale bounds on the same real list. Region k c quantifies over sorted unit lists longer than k+1 with initial sum below $\sqrt k$. Its induction hypothesis gives Three on **every** strictly shorter real list. HP.jointReduction proves HP.Conjecture61 from these three Region hypotheses. It uses strong induction, normalization, sorting and the first-passage theorem in the imported source. The following is the logical interface.

    Region 2 (1/8) → Region 3 (1/16) → Region 4 (9/256) → HP.Conjecture61

[Proven in Lean] HP.threeForOne takes a unit list, real a,x,t with $2a+x+t>0$ and
$2(2(a+t)^2+(x+t)^2+4)\le(2a+x+t)^2$. The only further premise is ScaleBound 2 (1/8) on the list obtained by prepending $(a+t)/2,(a+t)/2,(x+t)/2$. Its conclusion is $2P(Y>a)+P(Y>x)\le P(Y\ge t)$ with strict gains and inclusive loss. The proof uses expansion over the eight actual rows and nonnegativity. A seven-term head leaves room to prepend three signs before reaching the old length. The manuscript gives the general lemma separately.

[Proven in Lean] formal/Repairs.lean adds five local results. Their exact printed types and axiom reports are pinned in formal/repairs.txt.

* HP.lastTwoCharge takes a symmetric sign average, thresholds with nonnegative sum, a common lower bound L and a scalar bound conditional on L being nonnegative. It returns one for the negative branch and twice the supplied scalar bound otherwise.
* HP.zeroPrice gives the exact strict probability for any real list of energy zero, including a tie at zero.
* HP.phaseDistance proves the squared distance bound for unit vectors and positive W, R and D assuming separation. The article instantiates R with π√q. The scalar cosine analysis and the deduction of separation from the projection test remain outside this result.
* HP.groupWeight proves positivity, the half-weight bound and normalization of 1/p under p ≥ 2.
* HP.groupCost bounds the sum of strict sign-average probabilities for a finite family of at least two thresholds of nonnegative sum by the family size minus one. The permutation averaging over partitions is in article §6.

[Computed] leancheck.py calls Lean 4.19 on fresh build products in dependency order, rejects unchecked project constructs in the source scan, requires empty stderr and exact expected stdout, and checks 74 axiom reports for exactly propext, Classical.choice and Quot.sound. The build also rejects an attempted application of HP.groupWeight with only p ≥ 1. The two results from Joint have pinned types in formal/joint.txt. The original types and reports are in formal/expected.txt and formal/audit.txt. The offline runtime contains Lean and imported Mathlib objects. It does not provide a standalone comparator executable. These are kernel builds, definitional checks and pinned textual reports.

**Boundary.** No unconditional Lean proof of Specification.target is claimed. In particular the three regions are mathematical and computational obligations. The external probability inputs, full central inequality, generation and enclosure of tables, implementation of subdivisions, and all numerical discharges are not supplied as a complete sequence of kernel proof terms. A passing C++ process is never passed to Lean as an axiom.
